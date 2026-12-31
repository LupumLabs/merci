// merci.dev: search, tally filters, deep links, and run history over rendered
// rows. Without this script every group and row still opens by hand.
//
// A query is words separated by spaces. A row matches when it matches every
// word: `is:<token>` against the row's tokens, `in:<group>` against its
// group, anything else as a substring of its text. Matching groups open,
// others close, and a row whose match lies past its summary opens with the
// matching lines tinted.
//
// Runs: each `status.json` a project page is served with is recorded as a
// run of the current tenant, and each run shows what changed since the run
// before it. Tenants and runs live in this browser's storage for now; the
// store below is the interface a server-backed store will implement.
//
// The functions named `merci*` are pure and run under Node in the tests.

// Lowercases one code point at a time and keeps any code point whose lowercase
// has another UTF-16 length, such as U+0130, as it is. The folded text is
// then exactly as long as the original, so an offset found in one is the
// same offset in the other and every search range fits its text node.
function merciFold(text) {
  let out = "";
  for (const char of text) {
    const lower = char.toLowerCase();
    out += lower.length === char.length ? lower : char;
  }
  return out;
}

const MERCI_STATUS_SCHEMA = 1;
/** Claim standings, weakest first, as `status.json` spells them. */
const MERCI_CLAIM_ORDER = ["unsupported", "model-only", "open", "suspended", "supported"];
const MERCI_VERDICTS = [null, "pass", "open", "fail", "refused"];
const MERCI_FRESHNESS = ["current", "stale", "never-run"];
const MERCI_MAX_TEXT = 4096;
const MERCI_MAX_RUNS = 200;
const MERCI_TENANT = /^[a-z0-9][a-z0-9-]{0,39}$/;
const MERCI_PROJECT = /^[A-Za-z0-9][A-Za-z0-9._-]{0,159}$/;
const MERCI_RUN_ID = /^[0-9a-f]{64}$/;
const MERCI_HOLDS = "pass, current";
const MERCI_EMPTY_MERKLE_ROOT = "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855";
const MERCI_RECEIPT_SCHEMA = "merci.verify.receipt.v1";
const MERCI_CHECKPOINT_SCHEMA = "merci.ledger.checkpoint.v1";
const MERCI_INCLUSION_SCHEMA = "merci.ledger.inclusion_proof.v1";
const MERCI_CONSISTENCY_SCHEMA = "merci.ledger.consistency_proof.v1";
const MERCI_AUDIT_BUNDLE_SCHEMA = "merci.ledger.audit_bundle.v1";
const MERCI_POLICY_SCHEMA = "merci.ledger.policy.v1";
const MERCI_QUORUM_POLICY_SCHEMA = "merci.ledger.quorum_policy.v1";
const MERCI_QUORUM_BUNDLE_SCHEMA = "merci.ledger.quorum_bundle.v1";
const MERCI_MAX_CHECKPOINT_BYTES = 4096;
const MERCI_MAX_CHECKPOINT_JSON_NODES = 16;
const MERCI_MAX_PROOF_BUNDLE_BYTES = 65536;
const MERCI_MAX_CONSISTENCY_PROOF_LEN = 128;
const MERCI_MAX_PROOF_JSON_NODES = 256;
const MERCI_MAX_GOSSIP_CHECKPOINTS = 64;
const MERCI_MAX_GOSSIP_PROOFS = 128;
const MERCI_MAX_POLICY_BYTES = 131072;
const MERCI_MAX_QUORUM_POLICY_BYTES = 131072;
const MERCI_MAX_QUORUM_BUNDLE_BYTES = 4 * 1024 * 1024;
const MERCI_MAX_RECEIPT_BYTES = 1024 * 1024;
const MERCI_MAX_RECEIPT_NODES = 65536;
const MERCI_MAX_LEDGER_JSON_BYTES = 256 * 1024 * 1024;
const MERCI_MAX_QUORUM_OBLIGATIONS = 32;
const MERCI_MAX_POLICY_LIST_LEN = 256;
const MERCI_MAX_JSON_NODES = 266240;
const MERCI_STEP_OUTCOMES = new Set(["executed", "failed", "skipped", "blocked"]);
const MERCI_DISPOSITIONS = new Set(["passed", "failed", "incomplete"]);

function merciHexToBytes(hex) {
  if (typeof hex !== "string" || !MERCI_RUN_ID.test(hex)) return null;
  const out = new Uint8Array(32);
  for (let i = 0; i < 32; i++) {
    out[i] = parseInt(hex.slice(i * 2, i * 2 + 2), 16);
  }
  return out;
}

function merciBytesToHex(bytes) {
  let out = "";
  for (let i = 0; i < bytes.length; i++) {
    out += bytes[i].toString(16).padStart(2, "0");
  }
  return out;
}

function merciToNonNegBigInt(value) {
  if (typeof value === "bigint") return value >= 0n ? value : null;
  if (typeof value === "number" && Number.isSafeInteger(value) && value >= 0) {
    return BigInt(value);
  }
  return null;
}

// RFC 8785 canonical JSON serializer for receipt objects (UTF-16 code-unit key
// order, integer-only numbers, bounded depth and node count matching titania::jcs).
function merciJcs(value, maxNodes = Infinity) {
  let nodes = 0;
  const encode = (val, depth) => {
    if (depth > 16) throw new Error("JSON nesting depth exceeded");
    nodes += 1;
    if (nodes > maxNodes) throw new Error("JSON node budget exceeded");
    if (val === null || typeof val === "boolean") return JSON.stringify(val);
    if (typeof val === "number") {
      if (!Number.isSafeInteger(val)) {
        throw new Error("non-integer number rejected by RFC 8785 JCS profile");
      }
      return String(val);
    }
    if (typeof val === "string") return JSON.stringify(val);
    if (Array.isArray(val)) {
      return `[${val.map((item) => encode(item, depth + 1)).join(",")}]`;
    }
    if (typeof val === "object") {
      const keys = Object.keys(val).sort((a, b) => (a < b ? -1 : a > b ? 1 : 0));
      return `{${keys.map((k) => `${JSON.stringify(k)}:${encode(val[k], depth + 1)}`).join(",")}}`;
    }
    throw new Error(`unsupported JCS value type ${typeof val}`);
  };
  return encode(value, 0);
}

// Streams a fetch response with an enforced byte limit and abort support so
// oversized or obsolete downloads are cancelled immediately without buffering
// unbounded memory.
async function merciFetchBoundedBytes(url, maxBytes, signal = null) {
  const init = { cache: "no-cache" };
  if (signal) init.signal = signal;
  const resp = await fetch(url, init);
  if (!resp.ok) throw new Error(`${url}: HTTP ${resp.status}`);
  if (resp.headers && typeof resp.headers.get === "function") {
    const ce = resp.headers.get("content-encoding");
    const isIdentityEncoding =
      !ce || ce.trim() === "" || ce.trim().toLowerCase() === "identity";
    if (isIdentityEncoding) {
      const cl = resp.headers.get("content-length");
      if (typeof cl === "string" && /^\d+$/.test(cl.trim())) {
        const advertised = BigInt(cl.trim());
        if (advertised > BigInt(maxBytes)) {
          if (resp.body && typeof resp.body.cancel === "function") {
            await resp.body.cancel().catch(() => {});
          }
          throw new Error(`${url} exceeds ${maxBytes} byte limit`);
        }
      }
    }
  }
  if (resp.body && typeof resp.body.getReader === "function") {
    const reader = resp.body.getReader();
    const chunks = [];
    let total = 0;
    try {
      for (;;) {
        if (signal && signal.aborted) {
          await reader.cancel().catch(() => {});
          throw new Error(`${url}: aborted`);
        }
        const { done, value } = await reader.read();
        if (done) break;
        if (!value || value.byteLength === 0) continue;
        const chunk = value instanceof Uint8Array ? value : new Uint8Array(value);
        total += chunk.byteLength;
        if (total > maxBytes) {
          await reader.cancel().catch(() => {});
          throw new Error(`${url} exceeds ${maxBytes} byte limit`);
        }
        chunks.push(chunk);
      }
    } finally {
      if (typeof reader.releaseLock === "function") {
        try {
          reader.releaseLock();
        } catch {
          // Ignore release failures after cancellation.
        }
      }
    }
    const out = new Uint8Array(total);
    let offset = 0;
    for (const chunk of chunks) {
      out.set(chunk, offset);
      offset += chunk.byteLength;
    }
    return out;
  }
  const bytes = new Uint8Array(await resp.arrayBuffer());
  if (bytes.byteLength > maxBytes) {
    throw new Error(`${url} exceeds ${maxBytes} byte limit`);
  }
  return bytes;
}

async function merciSha256(bytes) {
  const digest = await globalThis.crypto.subtle.digest("SHA-256", bytes);
  return new Uint8Array(digest);
}

async function merciLeafHashHex(canonicalBytes) {
  const buf = new Uint8Array(1 + canonicalBytes.length);
  buf[0] = 0x00;
  buf.set(canonicalBytes, 1);
  return merciBytesToHex(await merciSha256(buf));
}

async function merciNodeHash(leftBytes, rightBytes) {
  const buf = new Uint8Array(65);
  buf[0] = 0x01;
  buf.set(leftBytes, 1);
  buf.set(rightBytes, 33);
  return merciSha256(buf);
}

// Executable RFC 9162 bit-level inclusion verifier matching
// Merci.Ledger.Merkle.verifyInclusionBits and titania::tree::verify_inclusion.
async function merciVerifyInclusion(leafHex, index, size, rootHex, proofHexList) {
  const idx = merciToNonNegBigInt(index);
  const sz = merciToNonNegBigInt(size);
  if (idx === null || sz === null || sz === 0n || idx >= sz) return false;
  const leafBytes = merciHexToBytes(leafHex);
  if (!leafBytes || !merciHexToBytes(rootHex) || !Array.isArray(proofHexList)) return false;

  let fn = idx;
  let sn = sz - 1n;
  let acc = leafBytes;
  for (const sibHex of proofHexList) {
    if (sn === 0n) return false;
    const sib = merciHexToBytes(sibHex);
    if (!sib) return false;
    if ((fn & 1n) === 1n || fn === sn) {
      acc = await merciNodeHash(sib, acc);
      while (fn !== 0n && (fn & 1n) === 0n) {
        fn >>= 1n;
        sn >>= 1n;
      }
    } else {
      acc = await merciNodeHash(acc, sib);
    }
    fn >>= 1n;
    sn >>= 1n;
  }
  return sn === 0n && merciBytesToHex(acc) === rootHex;
}

// Executable RFC 9162 bit-level consistency verifier matching
// Merci.Ledger.Merkle.verifyConsistencyBits and titania::tree::verify_consistency.
async function merciVerifyConsistency(fromSize, toSize, fromRootHex, toRootHex, proofHexList) {
  const m = merciToNonNegBigInt(fromSize);
  const n = merciToNonNegBigInt(toSize);
  if (m === null || n === null || m === 0n || m >= n) return false;
  const fromRootBytes = merciHexToBytes(fromRootHex);
  if (!fromRootBytes || !merciHexToBytes(toRootHex) || !Array.isArray(proofHexList)) return false;

  const isPow2 = (m & (m - 1n)) === 0n;
  let start = 0;
  let seed;
  if (isPow2) {
    seed = fromRootBytes;
  } else {
    if (proofHexList.length === 0) return false;
    seed = merciHexToBytes(proofHexList[0]);
    if (!seed) return false;
    start = 1;
  }
  let fn = m - 1n;
  let sn = n - 1n;
  while ((fn & 1n) === 1n) {
    fn >>= 1n;
    sn >>= 1n;
  }
  let fr = seed;
  let sr = seed;
  for (let i = start; i < proofHexList.length; i++) {
    if (sn === 0n) return false;
    const sib = merciHexToBytes(proofHexList[i]);
    if (!sib) return false;
    if ((fn & 1n) === 1n || fn === sn) {
      fr = await merciNodeHash(sib, fr);
      sr = await merciNodeHash(sib, sr);
      if ((fn & 1n) === 0n) {
        while (fn !== 0n && (fn & 1n) === 0n) {
          fn >>= 1n;
          sn >>= 1n;
        }
      }
    } else {
      sr = await merciNodeHash(sr, sib);
    }
    fn >>= 1n;
    sn >>= 1n;
  }
  return sn === 0n && merciBytesToHex(fr) === fromRootHex && merciBytesToHex(sr) === toRootHex;
}

const MERCI_GIT_OID = /^(?:[0-9a-f]{40}|[0-9a-f]{64})$/;
const MERCI_CONTROL_CHAR = /[\p{Cc}]/u;
const MERCI_RECEIPT_KEYS = new Set([
  "schema",
  "run_id",
  "base_head",
  "candidate_tree",
  "producer_sha256",
  "host_os",
  "host_arch",
  "manifest_sha256",
  "capture_manifest_sha256",
  "skip_lean",
  "skip_cache_get",
  "result",
  "steps",
]);
const MERCI_STEP_KEYS = new Set(["suite", "check", "outcome"]);
const MERCI_HEAD_KEYS = new Set(["size", "root"]);
const MERCI_CHECKPOINT_KEYS = new Set(["schema", "size", "root"]);
const MERCI_GOSSIP_OBSERVATION_KEYS = new Set(["label", "head"]);
const MERCI_INCLUSION_KEYS = new Set(["schema", "index", "leaf_hash", "head", "proof"]);
const MERCI_CONSISTENCY_KEYS = new Set(["schema", "from", "to", "proof"]);
const MERCI_AUDIT_BUNDLE_REQUIRED_KEYS = new Set(["schema", "receipt", "inclusion"]);
const MERCI_AUDIT_BUNDLE_ALLOWED_KEYS = new Set(["schema", "receipt", "inclusion", "consistency"]);
const MERCI_POLICY_ALLOWED_KEYS = new Set([
  "schema",
  "require_passed",
  "require_consistency",
  "forbid_duplicate_steps",
  "candidate_tree",
  "base_head",
  "manifest_sha256",
  "capture_manifest_sha256",
  "allowed_producers",
  "allowed_hosts",
  "required_steps",
]);
const MERCI_HOST_KEYS = new Set(["os", "arch"]);
const MERCI_REQUIRED_STEP_KEYS = new Set(["suite", "check"]);
const MERCI_POLICY_SUMMARY_ALLOWED_KEYS = new Set([
  "matched",
  "rejected",
  "admitted_indices",
  "latest_admitted_index",
]);
const MERCI_QUORUM_POLICY_ALLOWED_KEYS = new Set([
  "schema",
  "require_consistency",
  "require_distinct_runs",
  "require_same_base_head",
  "require_same_manifest",
  "candidate_tree",
  "base_head",
  "obligations",
]);
const MERCI_QUORUM_OBLIGATION_ALLOWED_KEYS = new Set([
  "id",
  "require_passed",
  "forbid_duplicate_steps",
  "manifest_sha256",
  "capture_manifest_sha256",
  "allowed_producers",
  "allowed_hosts",
  "required_steps",
]);
const MERCI_QUORUM_BUNDLE_REQUIRED_KEYS = new Set(["schema", "candidate_tree", "head", "witnesses"]);
const MERCI_QUORUM_BUNDLE_ALLOWED_KEYS = new Set([
  "schema",
  "candidate_tree",
  "head",
  "consistency",
  "witnesses",
]);
const MERCI_QUORUM_WITNESS_KEYS = new Set(["obligation_id", "receipt", "inclusion"]);
const MERCI_QUORUM_SUMMARY_ALLOWED_KEYS = new Set([
  "admitted",
  "candidate_tree",
  "witnesses",
  "bundle_sha256",
  "reason",
]);
const MERCI_QUORUM_SUMMARY_WITNESS_KEYS = new Set([
  "obligation_id",
  "index",
  "run_id",
  "result",
  "leaf_hash",
  "candidate_tree",
  "base_head",
  "manifest_sha256",
]);

function merciIsPlainObject(value) {
  return Boolean(value) && typeof value === "object" && !Array.isArray(value);
}

function merciHasExactKeys(obj, allowed) {
  if (!merciIsPlainObject(obj)) return false;
  const keys = Object.keys(obj);
  return keys.length === allowed.size && keys.every((k) => allowed.has(k));
}

function merciIsHex64(value) {
  return typeof value === "string" && MERCI_RUN_ID.test(value);
}

function merciIsGitOid(value) {
  return typeof value === "string" && MERCI_GIT_OID.test(value);
}

function merciIsToken(value) {
  return typeof value === "string" && value.length > 0 && !MERCI_CONTROL_CHAR.test(value);
}

// Lexicographic Unicode code-point comparison matching Rust `str::cmp` (UTF-8 byte order).
function merciCmpCodePoints(a, b) {
  let i = 0;
  let j = 0;
  while (i < a.length && j < b.length) {
    const ca = a.codePointAt(i);
    const cb = b.codePointAt(j);
    if (ca !== cb) return ca < cb ? -1 : 1;
    i += ca > 0xffff ? 2 : 1;
    j += cb > 0xffff ? 2 : 1;
  }
  return a.length - b.length;
}

// Validates a `{ size, root }` tree head, enforcing canonical SHA-256("") when size === 0.
const MERCI_MAX_U64 = 18446744073709551615n;
function merciParseHead(head) {
  if (!merciHasExactKeys(head, MERCI_HEAD_KEYS)) return null;
  const sizeBig = merciToNonNegBigInt(head.size);
  if (sizeBig === null || sizeBig > MERCI_MAX_U64 || !merciIsHex64(head.root)) return null;
  if (sizeBig === 0n && head.root !== MERCI_EMPTY_MERKLE_ROOT) return null;
  const size = sizeBig <= BigInt(Number.MAX_SAFE_INTEGER) ? Number(sizeBig) : sizeBig;
  return { size, sizeBig, root: head.root };
}

// Validates a standalone `merci.ledger.checkpoint.v1` JSON object, matching
// src/ledger.rs::parse_checkpoint_bytes.
function merciParseCheckpoint(obj) {
  if (!merciHasExactKeys(obj, MERCI_CHECKPOINT_KEYS)) return null;
  if (obj.schema !== MERCI_CHECKPOINT_SCHEMA) return null;
  const parsed = merciParseHead({ size: obj.size, root: obj.root });
  if (!parsed) return null;
  return { size: parsed.size, root: parsed.root };
}

// Validates and synchronously snapshots a `merci.ledger.consistency_proof.v1`
// object without recursively cloning arbitrary untrusted subgraphs.
function merciSnapshotConsistencyBundle(bundle) {
  const fail = (error) => ({ ok: false, error });
  if (!merciHasExactKeys(bundle, MERCI_CONSISTENCY_KEYS)) {
    return fail("consistency proof bundle has missing or unknown fields");
  }
  if (bundle.schema !== MERCI_CONSISTENCY_SCHEMA) {
    return fail("unsupported consistency proof schema");
  }
  const fromHead = merciParseHead(bundle.from);
  const toHead = merciParseHead(bundle.to);
  if (!fromHead || !toHead) return fail("invalid consistency proof heads");
  if (fromHead.sizeBig === 0n || fromHead.sizeBig >= toHead.sizeBig) {
    return fail("consistency proof requires 0 < from.size < to.size");
  }
  if (!Array.isArray(bundle.proof) || bundle.proof.length > MERCI_MAX_CONSISTENCY_PROOF_LEN) {
    return fail(
      `consistency proof path must be an array of at most ${MERCI_MAX_CONSISTENCY_PROOF_LEN} digests`
    );
  }
  const proof = new Array(bundle.proof.length);
  for (let i = 0; i < bundle.proof.length; i++) {
    const hash = bundle.proof[i];
    if (!merciIsHex64(hash)) return fail(`consistency proof digest #${i} is invalid`);
    proof[i] = hash;
  }
  return {
    ok: true,
    bundle: {
      schema: MERCI_CONSISTENCY_SCHEMA,
      from: fromHead,
      to: toHead,
      proof,
    },
  };
}

// Offline RFC 9162 consistency proof bundle verifier matching
// src/ledger.rs::verify_consistency_bundle.
async function merciVerifyConsistencyBundle(bundle, expectedFrom = null, expectedTo = null) {
  const fail = (error) => ({ ok: false, error });
  const snap = merciSnapshotConsistencyBundle(bundle);
  if (!snap.ok) return snap;
  const { from: fromHead, to: toHead, proof } = snap.bundle;
  if (expectedFrom !== null) {
    const expFrom = merciParseHead(expectedFrom);
    if (!expFrom) return fail("invalid pinned earlier checkpoint");
    if (expFrom.sizeBig !== fromHead.sizeBig || expFrom.root !== fromHead.root) {
      return fail("consistency from-head does not match pinned earlier checkpoint");
    }
  }
  if (expectedTo !== null) {
    const expTo = merciParseHead(expectedTo);
    if (!expTo) return fail("invalid pinned target checkpoint");
    if (expTo.sizeBig !== toHead.sizeBig || expTo.root !== toHead.root) {
      return fail("consistency to-head does not match pinned target checkpoint");
    }
  }
  const ok = await merciVerifyConsistency(
    fromHead.sizeBig,
    toHead.sizeBig,
    fromHead.root,
    toHead.root,
    proof
  );
  if (!ok) return fail("RFC 9162 consistency verification failed");
  return {
    ok: true,
    from: { size: fromHead.size, root: fromHead.root },
    to: { size: toHead.size, root: toHead.root },
  };
}

// Offline multi-checkpoint gossip auditor and split-view equivocation detector
// matching src/ledger/gossip.rs::audit_gossip and
// lean/Merci/Ledger/Gossip.lean::auditGossipLinear.
async function merciAuditGossip(observations, proofs = [], signal = null) {
  const fail = (error) => ({ ok: false, error });
  if (!Array.isArray(observations) || observations.length === 0) {
    return fail("gossip audit requires at least one checkpoint observation");
  }
  if (observations.length > MERCI_MAX_GOSSIP_CHECKPOINTS) {
    return fail(
      `gossip audit accepts at most ${MERCI_MAX_GOSSIP_CHECKPOINTS} checkpoints, got ${observations.length}`
    );
  }
  if (!Array.isArray(proofs)) {
    return fail("gossip proofs must be an array");
  }
  if (proofs.length > MERCI_MAX_GOSSIP_PROOFS) {
    return fail(
      `gossip audit accepts at most ${MERCI_MAX_GOSSIP_PROOFS} consistency proofs, got ${proofs.length}`
    );
  }

  // Validate and synchronously snapshot observations and proofs upfront before
  // any async WebCrypto call so caller mutations cannot alter verified inputs
  // and malformed items fail immediately without cloning untrusted subgraphs.
  const snapObs = new Array(observations.length);
  for (let i = 0; i < observations.length; i++) {
    const obs = observations[i];
    if (!merciHasExactKeys(obs, MERCI_GOSSIP_OBSERVATION_KEYS)) {
      return fail(`observations[${i}] must have exact keys label and head`);
    }
    if (!merciIsToken(obs.label)) {
      return fail(`observations[${i}].label must be non-empty and free of control characters`);
    }
    const head = merciParseHead(obs.head);
    if (!head) return fail(`observations[${i}].head is invalid`);
    snapObs[i] = { label: obs.label, head };
  }
  const snapProofs = new Array(proofs.length);
  for (let i = 0; i < proofs.length; i++) {
    const snap = merciSnapshotConsistencyBundle(proofs[i]);
    if (!snap.ok) {
      return fail(`consistency proof #${i} invalid: ${snap.error}`);
    }
    snapProofs[i] = snap.bundle;
  }

  const bySize = new Map();
  const getBucket = (sizeBig, sizeVal) => {
    let bucket = bySize.get(sizeBig);
    if (!bucket) {
      bucket = {
        size: sizeVal,
        sizeBig,
        allRoots: new Set(),
        obsRoots: new Set(),
        witnesses: new Map(),
      };
      bySize.set(sizeBig, bucket);
    }
    return bucket;
  };
  const addWitness = (bucket, kind, label, root) => {
    const key = `${kind === "observation" ? "0" : "1"}\0${label}\0${root}`;
    if (!bucket.witnesses.has(key)) {
      bucket.witnesses.set(key, { kind, label, root });
    }
  };

  for (let i = 0; i < snapObs.length; i++) {
    const { label, head } = snapObs[i];
    const bucket = getBucket(head.sizeBig, head.size);
    bucket.allRoots.add(head.root);
    bucket.obsRoots.add(head.root);
    addWitness(bucket, "observation", label, head.root);
  }

  const directEdges = new Set();
  for (let i = 0; i < snapProofs.length; i++) {
    if (signal && signal.aborted) return fail("gossip audit aborted");
    const { from: fromHead, to: toHead, proof } = snapProofs[i];
    const ok = await merciVerifyConsistency(
      fromHead.sizeBig,
      toHead.sizeBig,
      fromHead.root,
      toHead.root,
      proof
    );
    if (signal && signal.aborted) return fail("gossip audit aborted");
    if (!ok) {
      return fail(`consistency proof #${i} invalid: RFC 9162 consistency verification failed`);
    }
    const fromBucket = getBucket(fromHead.sizeBig, fromHead.size);
    fromBucket.allRoots.add(fromHead.root);
    addWitness(fromBucket, "proof_endpoint", `proof[${i}].from`, fromHead.root);

    const toBucket = getBucket(toHead.sizeBig, toHead.size);
    toBucket.allRoots.add(toHead.root);
    addWitness(toBucket, "proof_endpoint", `proof[${i}].to`, toHead.root);

    directEdges.add(`${fromHead.sizeBig}->${toHead.sizeBig}`);
  }

  const sortedSizes = [...bySize.keys()].sort((a, b) => (a < b ? -1 : a > b ? 1 : 0));
  const conflicts = [];
  let hasDirectEquivocation = false;
  for (const sizeBig of sortedSizes) {
    const bucket = bySize.get(sizeBig);
    if (bucket.allRoots.size > 1) {
      const betweenObservations = bucket.obsRoots.size > 1;
      if (betweenObservations) hasDirectEquivocation = true;
      const roots = [...bucket.allRoots].sort(merciCmpCodePoints);
      const witnesses = [...bucket.witnesses.values()].sort((a, b) => {
        if (a.kind !== b.kind) return a.kind === "observation" ? -1 : 1;
        const lbl = merciCmpCodePoints(a.label, b.label);
        if (lbl !== 0) return lbl;
        return merciCmpCodePoints(a.root, b.root);
      });
      conflicts.push({
        size: bucket.size,
        between_observations: betweenObservations,
        roots,
        witnesses,
      });
    }
  }
  if (conflicts.length > 0) {
    return {
      ok: true,
      verdict: hasDirectEquivocation ? "equivocation" : "proof_conflict",
      checkpoints_checked: snapObs.length,
      proofs_verified: snapProofs.length,
      timeline: [],
      conflicts,
      gaps: [],
    };
  }

  const timeline = sortedSizes.map((sizeBig) => {
    const bucket = bySize.get(sizeBig);
    const [root] = bucket.allRoots;
    return { size: bucket.size, root };
  });
  const gaps = [];
  for (let i = 0; i + 1 < timeline.length; i++) {
    const from = timeline[i];
    const to = timeline[i + 1];
    const fromBig = BigInt(from.size);
    const toBig = BigInt(to.size);
    if (fromBig === 0n || directEdges.has(`${fromBig}->${toBig}`)) continue;
    gaps.push({ from, to });
  }
  return {
    ok: true,
    verdict: gaps.length === 0 ? "consistent" : "incomplete",
    checkpoints_checked: snapObs.length,
    proofs_verified: snapProofs.length,
    timeline,
    conflicts: [],
    gaps,
  };
}

// Accepts either a canonical string variant or serde's legacy externally-tagged
// unit-variant object (`{"passed":null}`) for committed historical receipts.
function merciDecodeEnum(value, allowed) {
  if (typeof value === "string") {
    return allowed.has(value) ? value : null;
  }
  if (merciIsPlainObject(value)) {
    const keys = Object.keys(value);
    if (keys.length === 1 && allowed.has(keys[0]) && value[keys[0]] === null) {
      return keys[0];
    }
  }
  return null;
}

// Verifies that every displayed ledger.json entry field equals the Merkle-verified
// committed receipt (normalizing only legacy externally-tagged unit-variant enums).
function merciEntryMatchesCommittedReceipt(entry, committed) {
  if (
    committed.run_id !== entry.run_id ||
    committed.base_head !== entry.base_head ||
    committed.candidate_tree !== entry.candidate_tree ||
    committed.producer_sha256 !== entry.producer_sha256 ||
    committed.host_os !== entry.host_os ||
    committed.host_arch !== entry.host_arch ||
    committed.manifest_sha256 !== entry.manifest_sha256 ||
    committed.capture_manifest_sha256 !== entry.capture_manifest_sha256 ||
    committed.skip_lean !== entry.skip_lean ||
    committed.skip_cache_get !== entry.skip_cache_get ||
    merciDecodeEnum(committed.result, MERCI_DISPOSITIONS) !== entry.result
  ) {
    return false;
  }
  if (
    !Array.isArray(entry.steps) ||
    !Array.isArray(committed.steps) ||
    entry.steps.length !== committed.steps.length
  ) {
    return false;
  }
  for (let i = 0; i < entry.steps.length; i++) {
    const displayed = entry.steps[i];
    const verified = committed.steps[i];
    if (
      !merciHasExactKeys(displayed, MERCI_STEP_KEYS) ||
      displayed.suite !== verified.suite ||
      displayed.check !== verified.check ||
      displayed.outcome !== merciDecodeEnum(verified.outcome, MERCI_STEP_OUTCOMES)
    ) {
      return false;
    }
  }
  return true;
}

// Receipt admission check matching Merci.Ledger.Receipt.admitDisposition
// and src/ledger.rs::admit_committed_receipt.
function merciAdmitDisposition(receipt) {
  if (!merciHasExactKeys(receipt, MERCI_RECEIPT_KEYS)) return false;
  if (receipt.schema !== MERCI_RECEIPT_SCHEMA) return false;
  if (!merciIsHex64(receipt.run_id)) return false;
  if (!merciIsGitOid(receipt.base_head)) return false;
  if (!merciIsGitOid(receipt.candidate_tree)) return false;
  if (!merciIsHex64(receipt.producer_sha256)) return false;
  if (!merciIsHex64(receipt.manifest_sha256)) return false;
  if (receipt.capture_manifest_sha256 !== "unused" && !merciIsHex64(receipt.capture_manifest_sha256)) {
    return false;
  }
  if (!merciIsToken(receipt.host_os) || !merciIsToken(receipt.host_arch)) return false;
  if (typeof receipt.skip_lean !== "boolean" || typeof receipt.skip_cache_get !== "boolean") return false;
  const result = merciDecodeEnum(receipt.result, MERCI_DISPOSITIONS);
  if (result === null) return false;
  if (!Array.isArray(receipt.steps) || receipt.steps.length === 0) return false;
  let hasFailed = false;
  let hasBlocked = false;
  let hasSkipped = false;
  for (const step of receipt.steps) {
    if (!merciHasExactKeys(step, MERCI_STEP_KEYS)) return false;
    if (!merciIsToken(step.suite) || !merciIsToken(step.check)) return false;
    const outcome = merciDecodeEnum(step.outcome, MERCI_STEP_OUTCOMES);
    if (outcome === null) return false;
    if (outcome === "failed") hasFailed = true;
    if (outcome === "blocked") hasBlocked = true;
    if (outcome === "skipped") hasSkipped = true;
  }
  if (hasSkipped && !receipt.skip_lean) return false;
  if (result === "passed") {
    return !receipt.skip_lean && !receipt.skip_cache_get && !hasFailed && !hasBlocked && !hasSkipped;
  }
  if (result === "incomplete") {
    return !hasFailed && !hasBlocked && (receipt.skip_lean || receipt.skip_cache_get || hasSkipped);
  }
  return hasFailed || hasBlocked || hasSkipped;
}

// Synchronously snapshots JSON-like data before any `await` so caller-side
// mutations while async WebCrypto calls are in flight cannot alter the verified
// bundle, receipt, policy, or pinned checkpoint heads.
function merciDeepClone(value, depth = 0) {
  if (depth > 32) throw new Error("nesting depth exceeded");
  if (value === null || typeof value !== "object") return value;
  if (Array.isArray(value)) {
    return value.map((item) => merciDeepClone(item, depth + 1));
  }
  const out = {};
  for (const key of Object.keys(value)) {
    Object.defineProperty(out, key, {
      value: merciDeepClone(value[key], depth + 1),
      enumerable: true,
      writable: true,
      configurable: true,
    });
  }
  return out;
}

// Strict RFC 8259 JSON parser that rejects duplicate object keys at every depth,
// leading UTF-8 BOM, trailing tokens, excessive nesting, excessive node count,
// and (by default) fractional/exponent/out-of-range numbers to match titania::jcs.
function merciParseJsonNoDupKeys(text, maxNodes = MERCI_MAX_JSON_NODES, integerOnly = true) {
  if (typeof text !== "string" || text.length === 0 || text.charCodeAt(0) === 0xfeff) {
    throw new Error("invalid JSON input");
  }
  let pos = 0;
  let nodes = 0;
  const len = text.length;
  const numRe = /-?(?:0|[1-9]\d*)(?:\.\d+)?(?:[eE][+-]?\d+)?/y;
  const skipWs = () => {
    while (pos < len) {
      const c = text.charCodeAt(pos);
      if (c === 0x20 || c === 0x09 || c === 0x0a || c === 0x0d) pos += 1;
      else break;
    }
  };
  const parseString = () => {
    if (text[pos] !== '"') throw new Error("expected string");
    const start = pos;
    pos += 1;
    while (pos < len) {
      const ch = text.charCodeAt(pos);
      if (ch === 0x22) {
        pos += 1;
        return JSON.parse(text.slice(start, pos));
      }
      if (ch === 0x5c) {
        pos += 2;
        if (pos > len) throw new Error("unterminated string escape");
      } else if (ch < 0x20) {
        throw new Error("unescaped control character in string");
      } else {
        pos += 1;
      }
    }
    throw new Error("unterminated string");
  };
  const parseValue = (depth) => {
    if (depth > 16) throw new Error("JSON nesting depth exceeded");
    nodes += 1;
    if (nodes > maxNodes) throw new Error("JSON node budget exceeded");
    skipWs();
    if (pos >= len) throw new Error("unexpected end of JSON");
    const ch = text[pos];
    if (ch === "{") {
      pos += 1;
      const obj = {};
      const seen = new Set();
      skipWs();
      if (text[pos] === "}") {
        pos += 1;
        return obj;
      }
      for (;;) {
        skipWs();
        const key = parseString();
        if (seen.has(key)) throw new Error(`duplicate JSON key "${key}"`);
        seen.add(key);
        skipWs();
        if (text[pos] !== ":") throw new Error("expected ':'");
        pos += 1;
        const val = parseValue(depth + 1);
        Object.defineProperty(obj, key, {
          value: val,
          enumerable: true,
          writable: true,
          configurable: true,
        });
        skipWs();
        if (text[pos] === ",") {
          pos += 1;
          continue;
        }
        if (text[pos] === "}") {
          pos += 1;
          return obj;
        }
        throw new Error("expected ',' or '}'");
      }
    }
    if (ch === "[") {
      pos += 1;
      const arr = [];
      skipWs();
      if (text[pos] === "]") {
        pos += 1;
        return arr;
      }
      for (;;) {
        arr.push(parseValue(depth + 1));
        skipWs();
        if (text[pos] === ",") {
          pos += 1;
          continue;
        }
        if (text[pos] === "]") {
          pos += 1;
          return arr;
        }
        throw new Error("expected ',' or ']'");
      }
    }
    if (ch === '"') return parseString();
    if (text.startsWith("true", pos)) {
      pos += 4;
      return true;
    }
    if (text.startsWith("false", pos)) {
      pos += 5;
      return false;
    }
    if (text.startsWith("null", pos)) {
      pos += 4;
      return null;
    }
    numRe.lastIndex = pos;
    const numMatch = numRe.exec(text);
    if (numMatch) {
      const rawNum = numMatch[0];
      pos += rawNum.length;
      if (integerOnly) {
        if (
          rawNum === "-0" ||
          rawNum.includes(".") ||
          rawNum.includes("e") ||
          rawNum.includes("E")
        ) {
          throw new Error("floating-point or exponent JSON numbers are forbidden");
        }
        const bi = BigInt(rawNum);
        if (bi < BigInt(Number.MIN_SAFE_INTEGER) || bi > BigInt(Number.MAX_SAFE_INTEGER)) {
          throw new Error("JSON integer out of safe range");
        }
        return Number(bi);
      }
      return JSON.parse(rawNum);
    }
    throw new Error("unexpected JSON token");
  };
  const result = parseValue(0);
  skipWs();
  if (pos !== len) throw new Error("trailing bytes after JSON value");
  return result;
}

// Client-side offline audit bundle verifier matching src/ledger.rs::verify_audit_bundle
// and Merci.Ledger.Soundness.verifyAuditBundle.
async function merciVerifyAuditBundle(bundle, expectedHead = null, expectedEarlier = null) {
  const fail = (error) => ({ ok: false, error });
  let snapBundle;
  let snapHead;
  let snapEarlier;
  try {
    snapBundle = merciDeepClone(bundle);
    snapHead = expectedHead === null ? null : merciDeepClone(expectedHead);
    snapEarlier = expectedEarlier === null ? null : merciDeepClone(expectedEarlier);
  } catch (err) {
    return fail(`invalid bundle structure: ${err.message}`);
  }
  bundle = snapBundle;
  expectedHead = snapHead;
  expectedEarlier = snapEarlier;
  if (!merciIsPlainObject(bundle)) return fail("bundle must be an object");
  const bundleKeys = Object.keys(bundle);
  if (
    !bundleKeys.every((k) => MERCI_AUDIT_BUNDLE_ALLOWED_KEYS.has(k)) ||
    ![...MERCI_AUDIT_BUNDLE_REQUIRED_KEYS].every((k) => Object.prototype.hasOwnProperty.call(bundle, k))
  ) {
    return fail("audit bundle has missing or unknown fields");
  }
  if (bundle.schema !== MERCI_AUDIT_BUNDLE_SCHEMA) return fail("unsupported audit bundle schema");
  if (!merciAdmitDisposition(bundle.receipt)) return fail("receipt failed disposition admission");
  const inc = bundle.inclusion;
  if (!merciHasExactKeys(inc, MERCI_INCLUSION_KEYS) || inc.schema !== MERCI_INCLUSION_SCHEMA) {
    return fail("invalid inclusion proof bundle");
  }
  if (!merciHasExactKeys(inc.head, MERCI_HEAD_KEYS)) return fail("invalid inclusion head");
  const headSize = merciToNonNegBigInt(inc.head.size);
  if (headSize === null || headSize === 0n || !merciIsHex64(inc.head.root)) {
    return fail("invalid inclusion head");
  }
  if (expectedHead !== null) {
    if (!merciHasExactKeys(expectedHead, MERCI_HEAD_KEYS)) {
      return fail("invalid pinned head");
    }
    const expSize = merciToNonNegBigInt(expectedHead.size);
    if (expSize === null || expSize !== headSize || !merciIsHex64(expectedHead.root) || expectedHead.root !== inc.head.root) {
      return fail("bundle head does not match pinned head");
    }
  }
  let canonical;
  try {
    canonical = merciJcs(bundle.receipt, MERCI_MAX_RECEIPT_NODES);
  } catch (err) {
    return fail(`canonicalization failed: ${err.message}`);
  }
  const canonicalBytes = new TextEncoder().encode(canonical);
  if (canonicalBytes.byteLength > MERCI_MAX_RECEIPT_BYTES) {
    return fail(`receipt exceeds maximum size of ${MERCI_MAX_RECEIPT_BYTES} bytes`);
  }
  const computedLeaf = await merciLeafHashHex(canonicalBytes);
  if (!merciIsHex64(inc.leaf_hash) || computedLeaf !== inc.leaf_hash) return fail("receipt leaf hash mismatch");
  const incOk = await merciVerifyInclusion(computedLeaf, inc.index, headSize, inc.head.root, inc.proof);
  if (!incOk) return fail("RFC 9162 inclusion verification failed");

  let consistencyVerified = false;
  if (Object.prototype.hasOwnProperty.call(bundle, "consistency")) {
    const con = bundle.consistency;
    if (!merciHasExactKeys(con, MERCI_CONSISTENCY_KEYS) || con.schema !== MERCI_CONSISTENCY_SCHEMA) {
      return fail("invalid consistency proof bundle");
    }
    if (!merciHasExactKeys(con.from, MERCI_HEAD_KEYS) || !merciHasExactKeys(con.to, MERCI_HEAD_KEYS)) {
      return fail("invalid consistency heads");
    }
    const toSize = merciToNonNegBigInt(con.to.size);
    if (toSize !== headSize || !merciIsHex64(con.to.root) || con.to.root !== inc.head.root) {
      return fail("consistency target head disagrees with inclusion head");
    }
    if (expectedEarlier !== null) {
      if (!merciHasExactKeys(expectedEarlier, MERCI_HEAD_KEYS)) {
        return fail("invalid pinned earlier checkpoint");
      }
      const expFromSize = merciToNonNegBigInt(expectedEarlier.size);
      const conFromSize = merciToNonNegBigInt(con.from.size);
      if (
        expFromSize === null ||
        expFromSize !== conFromSize ||
        !merciIsHex64(expectedEarlier.root) ||
        expectedEarlier.root !== con.from.root
      ) {
        return fail("consistency from-head does not match pinned earlier checkpoint");
      }
    }
    const conOk = await merciVerifyConsistency(con.from.size, con.to.size, con.from.root, con.to.root, con.proof);
    if (!conOk) return fail("RFC 9162 consistency verification failed");
    consistencyVerified = true;
  } else if (expectedEarlier !== null) {
    if (!merciHasExactKeys(expectedEarlier, MERCI_HEAD_KEYS)) {
      return fail("invalid pinned earlier checkpoint");
    }
    const expFromSize = merciToNonNegBigInt(expectedEarlier.size);
    if (expFromSize === null || !merciIsHex64(expectedEarlier.root)) {
      return fail("invalid pinned earlier checkpoint");
    }
    const isEmptyGenesis = expFromSize === 0n && expectedEarlier.root === MERCI_EMPTY_MERKLE_ROOT;
    const isSameHead = expFromSize === headSize && expectedEarlier.root === inc.head.root;
    if (!isEmptyGenesis && !isSameHead) {
      return fail("audit bundle omits required consistency proof or disagrees with earlier checkpoint");
    }
    consistencyVerified = true;
  }

  return {
    ok: true,
    index: inc.index,
    run_id: bundle.receipt.run_id,
    result: merciDecodeEnum(bundle.receipt.result, MERCI_DISPOSITIONS),
    leaf_hash: computedLeaf,
    head: inc.head,
    consistency_verified: consistencyVerified,
  };
}

// Validates and normalizes a `merci.ledger.policy.v1` JSON object, matching
// src/ledger/policy.rs::AuditPolicy::validate.
function merciValidatePolicy(policy) {
  if (!merciIsPlainObject(policy)) return null;
  const keys = Object.keys(policy);
  if (!keys.every((k) => MERCI_POLICY_ALLOWED_KEYS.has(k))) return null;
  if (policy.schema !== MERCI_POLICY_SCHEMA) return null;

  const has = (k) => Object.prototype.hasOwnProperty.call(policy, k);
  const reqBool = (k, def) => {
    if (!has(k)) return def;
    return typeof policy[k] === "boolean" ? policy[k] : null;
  };
  const requirePassed = reqBool("require_passed", true);
  const requireConsistency = reqBool("require_consistency", false);
  const forbidDuplicateSteps = reqBool("forbid_duplicate_steps", false);
  if (requirePassed === null || requireConsistency === null || forbidDuplicateSteps === null) {
    return null;
  }

  let candidateTree = null;
  if (has("candidate_tree")) {
    if (!merciIsGitOid(policy.candidate_tree)) return null;
    candidateTree = policy.candidate_tree;
  }
  let baseHead = null;
  if (has("base_head")) {
    if (!merciIsGitOid(policy.base_head)) return null;
    baseHead = policy.base_head;
  }
  let manifestSha256 = null;
  if (has("manifest_sha256")) {
    if (!merciIsHex64(policy.manifest_sha256)) return null;
    manifestSha256 = policy.manifest_sha256;
  }
  let captureManifestSha256 = null;
  if (has("capture_manifest_sha256")) {
    if (policy.capture_manifest_sha256 !== "unused" && !merciIsHex64(policy.capture_manifest_sha256)) {
      return null;
    }
    captureManifestSha256 = policy.capture_manifest_sha256;
  }

  const allowedProducers = [];
  if (has("allowed_producers")) {
    if (!Array.isArray(policy.allowed_producers) || policy.allowed_producers.length > MERCI_MAX_POLICY_LIST_LEN) {
      return null;
    }
    const seen = new Set();
    for (const prod of policy.allowed_producers) {
      if (!merciIsHex64(prod) || seen.has(prod)) return null;
      seen.add(prod);
      allowedProducers.push(prod);
    }
  }

  const allowedHosts = [];
  if (has("allowed_hosts")) {
    if (!Array.isArray(policy.allowed_hosts) || policy.allowed_hosts.length > MERCI_MAX_POLICY_LIST_LEN) {
      return null;
    }
    const seen = new Set();
    for (const host of policy.allowed_hosts) {
      if (!merciHasExactKeys(host, MERCI_HOST_KEYS)) return null;
      if (!merciIsToken(host.os) || !merciIsToken(host.arch)) return null;
      const key = `${host.os}\0${host.arch}`;
      if (seen.has(key)) return null;
      seen.add(key);
      allowedHosts.push({ os: host.os, arch: host.arch });
    }
  }

  const requiredSteps = [];
  if (has("required_steps")) {
    if (!Array.isArray(policy.required_steps) || policy.required_steps.length > MERCI_MAX_POLICY_LIST_LEN) {
      return null;
    }
    const seen = new Set();
    for (const step of policy.required_steps) {
      if (!merciHasExactKeys(step, MERCI_REQUIRED_STEP_KEYS)) return null;
      if (!merciIsToken(step.suite) || !merciIsToken(step.check)) return null;
      const key = `${step.suite}\0${step.check}`;
      if (seen.has(key)) return null;
      seen.add(key);
      requiredSteps.push({ suite: step.suite, check: step.check });
    }
  }

  const out = {
    schema: MERCI_POLICY_SCHEMA,
    require_passed: requirePassed,
    require_consistency: requireConsistency,
    forbid_duplicate_steps: forbidDuplicateSteps,
    allowed_producers: allowedProducers,
    allowed_hosts: allowedHosts,
    required_steps: requiredSteps,
  };
  if (candidateTree !== null) out.candidate_tree = candidateTree;
  if (baseHead !== null) out.base_head = baseHead;
  if (manifestSha256 !== null) out.manifest_sha256 = manifestSha256;
  if (captureManifestSha256 !== null) out.capture_manifest_sha256 = captureManifestSha256;
  return out;
}

// Monotonically tightens an optional normalized policy with a candidate_tree pin.
function merciTightenPolicy(basePolicy, pinTree) {
  if (!pinTree) return { ok: true, policy: basePolicy };
  if (!merciIsGitOid(pinTree)) {
    return { ok: false, error: "Pinned candidate tree must be 40 or 64 lowercase hex digits." };
  }
  if (!basePolicy) {
    return {
      ok: true,
      policy: {
        schema: MERCI_POLICY_SCHEMA,
        require_passed: true,
        require_consistency: false,
        forbid_duplicate_steps: false,
        candidate_tree: pinTree,
        allowed_producers: [],
        allowed_hosts: [],
        required_steps: [],
      },
    };
  }
  if (
    Object.prototype.hasOwnProperty.call(basePolicy, "candidate_tree") &&
    basePolicy.candidate_tree !== pinTree
  ) {
    return {
      ok: false,
      error: "Pinned candidate tree conflicts with active policy candidate_tree.",
    };
  }
  return { ok: true, policy: { ...basePolicy, candidate_tree: pinTree } };
}

// Evaluates a `merci.ledger.policy.v1` policy against a verified receipt,
// matching src/ledger/policy.rs::evaluate_receipt_fields and
// lean/Merci/Ledger/Policy.lean::evaluatePolicy.
function merciEvaluatePolicy(policy, receipt, consistencyVerified) {
  const norm = merciValidatePolicy(policy);
  if (!norm) return { ok: false, error: "invalid audit policy" };
  if (!merciAdmitDisposition(receipt)) {
    return { ok: false, error: "receipt failed disposition admission" };
  }
  const has = (k) => Object.prototype.hasOwnProperty.call(norm, k);
  const result = merciDecodeEnum(receipt.result, MERCI_DISPOSITIONS);
  const violations = [];
  if (norm.require_passed && (result !== "passed" || receipt.skip_lean || receipt.skip_cache_get)) {
    violations.push({ kind: "not_passed", actual: result });
  }
  if (norm.require_consistency && !consistencyVerified) {
    violations.push({ kind: "consistency_not_verified" });
  }
  if (has("candidate_tree") && receipt.candidate_tree !== norm.candidate_tree) {
    violations.push({
      kind: "candidate_tree_mismatch",
      expected: norm.candidate_tree,
      actual: receipt.candidate_tree,
    });
  }
  if (has("base_head") && receipt.base_head !== norm.base_head) {
    violations.push({
      kind: "base_head_mismatch",
      expected: norm.base_head,
      actual: receipt.base_head,
    });
  }
  if (has("manifest_sha256") && receipt.manifest_sha256 !== norm.manifest_sha256) {
    violations.push({
      kind: "manifest_sha256_mismatch",
      expected: norm.manifest_sha256,
      actual: receipt.manifest_sha256,
    });
  }
  if (has("capture_manifest_sha256") && receipt.capture_manifest_sha256 !== norm.capture_manifest_sha256) {
    violations.push({
      kind: "capture_manifest_sha256_mismatch",
      expected: norm.capture_manifest_sha256,
      actual: receipt.capture_manifest_sha256,
    });
  }
  if (norm.allowed_producers.length > 0 && !norm.allowed_producers.includes(receipt.producer_sha256)) {
    violations.push({ kind: "producer_not_allowed", actual: receipt.producer_sha256 });
  }
  if (
    norm.allowed_hosts.length > 0 &&
    !norm.allowed_hosts.some((h) => h.os === receipt.host_os && h.arch === receipt.host_arch)
  ) {
    violations.push({
      kind: "host_not_allowed",
      host_os: receipt.host_os,
      host_arch: receipt.host_arch,
    });
  }
  if (norm.forbid_duplicate_steps) {
    const seen = new Set();
    const reported = new Set();
    for (const step of receipt.steps) {
      const key = `${step.suite}\0${step.check}`;
      if (seen.has(key) && !reported.has(key)) {
        reported.add(key);
        violations.push({ kind: "duplicate_step", suite: step.suite, check: step.check });
      }
      seen.add(key);
    }
  }
  for (const req of norm.required_steps) {
    let found = false;
    let firstBad = null;
    for (const step of receipt.steps) {
      if (step.suite === req.suite && step.check === req.check) {
        found = true;
        const outcome = merciDecodeEnum(step.outcome, MERCI_STEP_OUTCOMES);
        if (outcome !== "executed" && firstBad === null) {
          firstBad = outcome;
        }
      }
    }
    if (!found) {
      violations.push({ kind: "missing_required_step", suite: req.suite, check: req.check });
    } else if (firstBad !== null) {
      violations.push({
        kind: "required_step_not_executed",
        suite: req.suite,
        check: req.check,
        outcome: firstBad,
      });
    }
  }
  return { ok: true, admitted: violations.length === 0, violations };
}

// Client-side combined RFC 9162 audit bundle + release-policy gate matching
// src/ledger/policy.rs::evaluate_audit_bundle_policy and
// lean/Merci/Ledger/Policy.lean::verifyAndGateAuditBundle.
async function merciVerifyAndGateAuditBundle(bundle, policy, expectedHead = null, expectedEarlier = null) {
  let snapBundle;
  let snapHead;
  let snapEarlier;
  try {
    snapBundle = merciDeepClone(bundle);
    snapHead = expectedHead === null ? null : merciDeepClone(expectedHead);
    snapEarlier = expectedEarlier === null ? null : merciDeepClone(expectedEarlier);
  } catch (err) {
    return { ok: false, error: `invalid bundle structure: ${err.message}` };
  }
  const norm = merciValidatePolicy(policy);
  if (!norm) return { ok: false, error: "invalid audit policy" };
  const verified = await merciVerifyAuditBundle(snapBundle, snapHead, snapEarlier);
  if (!verified.ok) return verified;
  const evalRes = merciEvaluatePolicy(norm, snapBundle.receipt, verified.consistency_verified);
  if (!evalRes.ok) return evalRes;
  return {
    ...verified,
    admitted: evalRes.admitted,
    violations: evalRes.violations,
  };
}

function merciObligationToAuditPolicy(ob) {
  const out = {
    schema: MERCI_POLICY_SCHEMA,
    require_passed: ob.require_passed,
    require_consistency: false,
    forbid_duplicate_steps: ob.forbid_duplicate_steps,
    allowed_producers: ob.allowed_producers,
    allowed_hosts: ob.allowed_hosts,
    required_steps: ob.required_steps,
  };
  if (Object.prototype.hasOwnProperty.call(ob, "manifest_sha256")) {
    out.manifest_sha256 = ob.manifest_sha256;
  }
  if (Object.prototype.hasOwnProperty.call(ob, "capture_manifest_sha256")) {
    out.capture_manifest_sha256 = ob.capture_manifest_sha256;
  }
  return out;
}

// Validates and normalizes a `merci.ledger.quorum_policy.v1` JSON object,
// matching src/ledger/quorum.rs::QuorumPolicy::validate.
function merciValidateQuorumPolicy(policy) {
  if (!merciIsPlainObject(policy)) return null;
  const keys = Object.keys(policy);
  if (!keys.every((k) => MERCI_QUORUM_POLICY_ALLOWED_KEYS.has(k))) return null;
  if (policy.schema !== MERCI_QUORUM_POLICY_SCHEMA) return null;

  const has = (obj, k) => Object.prototype.hasOwnProperty.call(obj, k);
  const reqBool = (obj, k, def) => {
    if (!has(obj, k)) return def;
    return typeof obj[k] === "boolean" ? obj[k] : null;
  };
  const requireConsistency = reqBool(policy, "require_consistency", false);
  const requireDistinctRuns = reqBool(policy, "require_distinct_runs", true);
  const requireSameBaseHead = reqBool(policy, "require_same_base_head", false);
  const requireSameManifest = reqBool(policy, "require_same_manifest", false);
  if (
    requireConsistency === null ||
    requireDistinctRuns === null ||
    requireSameBaseHead === null ||
    requireSameManifest === null
  ) {
    return null;
  }

  let candidateTree = null;
  if (has(policy, "candidate_tree")) {
    if (!merciIsGitOid(policy.candidate_tree)) return null;
    candidateTree = policy.candidate_tree;
  }
  let baseHead = null;
  if (has(policy, "base_head")) {
    if (!merciIsGitOid(policy.base_head)) return null;
    baseHead = policy.base_head;
  }
  if (
    !Array.isArray(policy.obligations) ||
    policy.obligations.length === 0 ||
    policy.obligations.length > MERCI_MAX_QUORUM_OBLIGATIONS
  ) {
    return null;
  }

  const seenIds = new Set();
  const obligations = [];
  for (const ob of policy.obligations) {
    if (!merciIsPlainObject(ob)) return null;
    const obKeys = Object.keys(ob);
    if (!obKeys.every((k) => MERCI_QUORUM_OBLIGATION_ALLOWED_KEYS.has(k))) return null;
    if (!merciIsToken(ob.id) || seenIds.has(ob.id)) return null;
    seenIds.add(ob.id);
    const asPolicy = { schema: MERCI_POLICY_SCHEMA };
    for (const k of obKeys) {
      if (k !== "id") asPolicy[k] = ob[k];
    }
    const normOb = merciValidatePolicy(asPolicy);
    if (!normOb) return null;
    const normalized = {
      id: ob.id,
      require_passed: normOb.require_passed,
      forbid_duplicate_steps: normOb.forbid_duplicate_steps,
      allowed_producers: normOb.allowed_producers,
      allowed_hosts: normOb.allowed_hosts,
      required_steps: normOb.required_steps,
    };
    if (has(normOb, "manifest_sha256")) normalized.manifest_sha256 = normOb.manifest_sha256;
    if (has(normOb, "capture_manifest_sha256")) {
      normalized.capture_manifest_sha256 = normOb.capture_manifest_sha256;
    }
    obligations.push(normalized);
  }

  const out = {
    schema: MERCI_QUORUM_POLICY_SCHEMA,
    require_consistency: requireConsistency,
    require_distinct_runs: requireDistinctRuns,
    require_same_base_head: requireSameBaseHead,
    require_same_manifest: requireSameManifest,
    obligations,
  };
  if (candidateTree !== null) out.candidate_tree = candidateTree;
  if (baseHead !== null) out.base_head = baseHead;
  return out;
}

// Monotonically tightens a normalized quorum policy with optional Git OID pins.
function merciTightenQuorumPolicy(basePolicy, pinTree = "", pinBase = "") {
  if (!basePolicy) return { ok: true, policy: null };
  const out = { ...basePolicy };
  if (pinTree) {
    if (!merciIsGitOid(pinTree)) {
      return { ok: false, error: "Pinned candidate tree must be 40 or 64 lowercase hex digits." };
    }
    if (
      Object.prototype.hasOwnProperty.call(out, "candidate_tree") &&
      out.candidate_tree !== pinTree
    ) {
      return {
        ok: false,
        error: "Pinned candidate tree conflicts with active quorum policy candidate_tree.",
      };
    }
    out.candidate_tree = pinTree;
  }
  if (pinBase) {
    if (!merciIsGitOid(pinBase)) {
      return { ok: false, error: "Pinned base head must be 40 or 64 lowercase hex digits." };
    }
    if (Object.prototype.hasOwnProperty.call(out, "base_head") && out.base_head !== pinBase) {
      return {
        ok: false,
        error: "Pinned base head conflicts with active quorum policy base_head.",
      };
    }
    out.base_head = pinBase;
  }
  return { ok: true, policy: out };
}

// Client-side offline multi-receipt quorum bundle verifier matching
// src/ledger/quorum.rs::verify_quorum_bundle.
async function merciVerifyQuorumBundle(bundle, expectedHead = null, expectedEarlier = null) {
  const fail = (error) => ({ ok: false, error });
  let snapBundle;
  let snapHead;
  let snapEarlier;
  try {
    snapBundle = merciDeepClone(bundle);
    snapHead = expectedHead === null ? null : merciDeepClone(expectedHead);
    snapEarlier = expectedEarlier === null ? null : merciDeepClone(expectedEarlier);
  } catch (err) {
    return fail(`invalid quorum bundle structure: ${err.message}`);
  }
  bundle = snapBundle;
  expectedHead = snapHead;
  expectedEarlier = snapEarlier;
  if (!merciIsPlainObject(bundle)) return fail("quorum bundle must be an object");
  const bundleKeys = Object.keys(bundle);
  if (
    !bundleKeys.every((k) => MERCI_QUORUM_BUNDLE_ALLOWED_KEYS.has(k)) ||
    ![...MERCI_QUORUM_BUNDLE_REQUIRED_KEYS].every((k) =>
      Object.prototype.hasOwnProperty.call(bundle, k)
    )
  ) {
    return fail("quorum bundle has missing or unknown fields");
  }
  if (bundle.schema !== MERCI_QUORUM_BUNDLE_SCHEMA) return fail("unsupported quorum bundle schema");
  if (!merciIsGitOid(bundle.candidate_tree)) return fail("invalid quorum bundle candidate_tree");
  if (!merciHasExactKeys(bundle.head, MERCI_HEAD_KEYS)) return fail("invalid quorum bundle head");
  const headSize = merciToNonNegBigInt(bundle.head.size);
  if (headSize === null || headSize === 0n || !merciIsHex64(bundle.head.root)) {
    return fail("invalid quorum bundle head");
  }
  if (expectedHead !== null) {
    if (!merciHasExactKeys(expectedHead, MERCI_HEAD_KEYS)) return fail("invalid pinned head");
    const expSize = merciToNonNegBigInt(expectedHead.size);
    if (
      expSize === null ||
      expSize !== headSize ||
      !merciIsHex64(expectedHead.root) ||
      expectedHead.root !== bundle.head.root
    ) {
      return fail("quorum bundle head does not match pinned head");
    }
  }
  if (
    !Array.isArray(bundle.witnesses) ||
    bundle.witnesses.length === 0 ||
    bundle.witnesses.length > MERCI_MAX_QUORUM_OBLIGATIONS
  ) {
    return fail("quorum bundle witnesses must contain 1..=32 entries");
  }

  let consistencyVerified = false;
  let earlierHead = null;
  if (Object.prototype.hasOwnProperty.call(bundle, "consistency")) {
    const con = bundle.consistency;
    if (!merciHasExactKeys(con, MERCI_CONSISTENCY_KEYS) || con.schema !== MERCI_CONSISTENCY_SCHEMA) {
      return fail("invalid consistency proof bundle");
    }
    if (!merciHasExactKeys(con.from, MERCI_HEAD_KEYS) || !merciHasExactKeys(con.to, MERCI_HEAD_KEYS)) {
      return fail("invalid consistency heads");
    }
    const toSize = merciToNonNegBigInt(con.to.size);
    if (toSize !== headSize || !merciIsHex64(con.to.root) || con.to.root !== bundle.head.root) {
      return fail("consistency target head disagrees with quorum bundle head");
    }
    if (expectedEarlier !== null) {
      if (!merciHasExactKeys(expectedEarlier, MERCI_HEAD_KEYS)) {
        return fail("invalid pinned earlier checkpoint");
      }
      const expFromSize = merciToNonNegBigInt(expectedEarlier.size);
      const conFromSize = merciToNonNegBigInt(con.from.size);
      if (
        expFromSize === null ||
        expFromSize !== conFromSize ||
        !merciIsHex64(expectedEarlier.root) ||
        expectedEarlier.root !== con.from.root
      ) {
        return fail("consistency from-head does not match pinned earlier checkpoint");
      }
    }
    const conOk = await merciVerifyConsistency(
      con.from.size,
      con.to.size,
      con.from.root,
      con.to.root,
      con.proof
    );
    if (!conOk) return fail("RFC 9162 consistency verification failed");
    consistencyVerified = true;
    earlierHead = con.from;
  } else if (expectedEarlier !== null) {
    if (!merciHasExactKeys(expectedEarlier, MERCI_HEAD_KEYS)) {
      return fail("invalid pinned earlier checkpoint");
    }
    const expFromSize = merciToNonNegBigInt(expectedEarlier.size);
    if (expFromSize === null || !merciIsHex64(expectedEarlier.root)) {
      return fail("invalid pinned earlier checkpoint");
    }
    const isEmptyGenesis = expFromSize === 0n && expectedEarlier.root === MERCI_EMPTY_MERKLE_ROOT;
    const isSameHead = expFromSize === headSize && expectedEarlier.root === bundle.head.root;
    if (!isEmptyGenesis && !isSameHead) {
      return fail(
        "quorum bundle omits required consistency proof or disagrees with earlier checkpoint"
      );
    }
    consistencyVerified = true;
    earlierHead = expectedEarlier;
  }

  const seenIds = new Set();
  const verifiedWitnesses = [];
  for (const w of bundle.witnesses) {
    if (!merciHasExactKeys(w, MERCI_QUORUM_WITNESS_KEYS)) {
      return fail("quorum witness entry has missing or unknown fields");
    }
    if (!merciIsToken(w.obligation_id)) return fail("invalid quorum witness obligation_id");
    if (seenIds.has(w.obligation_id)) {
      return fail(`duplicate quorum witness for obligation ${w.obligation_id}`);
    }
    seenIds.add(w.obligation_id);
    const single = {
      schema: MERCI_AUDIT_BUNDLE_SCHEMA,
      receipt: w.receipt,
      inclusion: w.inclusion,
    };
    const res = await merciVerifyAuditBundle(single, bundle.head, null);
    if (!res.ok) return fail(`witness ${w.obligation_id}: ${res.error}`);
    if (w.receipt.candidate_tree !== bundle.candidate_tree) {
      return fail(
        `witness ${w.obligation_id} candidate_tree disagrees with quorum bundle candidate_tree`
      );
    }
    verifiedWitnesses.push({
      obligation_id: w.obligation_id,
      index: res.index,
      run_id: res.run_id,
      result: res.result,
      leaf_hash: res.leaf_hash,
      candidate_tree: w.receipt.candidate_tree,
      base_head: w.receipt.base_head,
      manifest_sha256: w.receipt.manifest_sha256,
    });
  }

  const out = {
    ok: true,
    candidate_tree: bundle.candidate_tree,
    head: bundle.head,
    consistency_verified: consistencyVerified,
    witnesses: verifiedWitnesses,
  };
  if (earlierHead !== null) out.earlier_head = earlierHead;
  return out;
}

// Client-side combined RFC 9162 quorum bundle + quorum policy verifier matching
// src/ledger/quorum.rs::evaluate_quorum_bundle_policy and
// lean/Merci/Ledger/Quorum.lean::verifyQuorumBundle.
async function merciVerifyAndGateQuorumBundle(
  bundle,
  policy,
  expectedHead = null,
  expectedEarlier = null
) {
  let snapBundle;
  let snapHead;
  let snapEarlier;
  try {
    snapBundle = merciDeepClone(bundle);
    snapHead = expectedHead === null ? null : merciDeepClone(expectedHead);
    snapEarlier = expectedEarlier === null ? null : merciDeepClone(expectedEarlier);
  } catch (err) {
    return { ok: false, error: `invalid quorum bundle structure: ${err.message}` };
  }
  const norm = merciValidateQuorumPolicy(policy);
  if (!norm) return { ok: false, error: "invalid quorum policy" };
  const verified = await merciVerifyQuorumBundle(snapBundle, snapHead, snapEarlier);
  if (!verified.ok) return verified;

  const has = (obj, k) => Object.prototype.hasOwnProperty.call(obj, k);
  const violations = [];
  if (norm.require_consistency && !verified.consistency_verified) {
    violations.push({ kind: "consistency_not_verified" });
  }
  if (has(norm, "candidate_tree") && verified.candidate_tree !== norm.candidate_tree) {
    violations.push({
      kind: "candidate_tree_mismatch",
      expected: norm.candidate_tree,
      actual: verified.candidate_tree,
    });
  }

  const witnessById = new Map();
  for (let i = 0; i < verified.witnesses.length; i++) {
    witnessById.set(verified.witnesses[i].obligation_id, i);
  }

  const matched = [];
  for (const ob of norm.obligations) {
    if (!witnessById.has(ob.id)) {
      violations.push({ kind: "missing_obligation", obligation_id: ob.id });
    } else {
      matched.push([ob, witnessById.get(ob.id)]);
    }
  }

  if (has(norm, "base_head")) {
    for (const [ob, wIdx] of matched) {
      const w = verified.witnesses[wIdx];
      if (w.base_head !== norm.base_head) {
        violations.push({
          kind: "base_head_mismatch",
          obligation_id: ob.id,
          expected: norm.base_head,
          actual: w.base_head,
        });
      }
    }
  }

  if (norm.require_same_base_head && matched.length > 1) {
    const [firstOb, firstIdx] = matched[0];
    const firstBase = verified.witnesses[firstIdx].base_head;
    for (let i = 1; i < matched.length; i++) {
      const [ob, wIdx] = matched[i];
      const otherBase = verified.witnesses[wIdx].base_head;
      if (otherBase !== firstBase) {
        violations.push({
          kind: "base_head_divergence",
          first_obligation_id: firstOb.id,
          first_base_head: firstBase,
          other_obligation_id: ob.id,
          other_base_head: otherBase,
        });
      }
    }
  }

  if (norm.require_same_manifest && matched.length > 1) {
    const [firstOb, firstIdx] = matched[0];
    const firstMan = verified.witnesses[firstIdx].manifest_sha256;
    for (let i = 1; i < matched.length; i++) {
      const [ob, wIdx] = matched[i];
      const otherMan = verified.witnesses[wIdx].manifest_sha256;
      if (otherMan !== firstMan) {
        violations.push({
          kind: "manifest_divergence",
          first_obligation_id: firstOb.id,
          first_manifest_sha256: firstMan,
          other_obligation_id: ob.id,
          other_manifest_sha256: otherMan,
        });
      }
    }
  }

  if (norm.require_distinct_runs) {
    const seenRuns = new Map();
    for (const [ob, wIdx] of matched) {
      const runId = verified.witnesses[wIdx].run_id;
      if (seenRuns.has(runId)) {
        violations.push({
          kind: "duplicate_witness_run",
          run_id: runId,
          first_obligation_id: seenRuns.get(runId),
          second_obligation_id: ob.id,
        });
      } else {
        seenRuns.set(runId, ob.id);
      }
    }
  }

  for (const [ob, wIdx] of matched) {
    const obPol = merciObligationToAuditPolicy(ob);
    const receipt = snapBundle.witnesses[wIdx].receipt;
    const obEval = merciEvaluatePolicy(obPol, receipt, false);
    if (!obEval.ok) return obEval;
    if (!obEval.admitted) {
      const w = verified.witnesses[wIdx];
      violations.push({
        kind: "obligation_failed",
        obligation_id: ob.id,
        index: w.index,
        run_id: w.run_id,
        violations: obEval.violations,
      });
    }
  }

  return {
    ...verified,
    admitted: violations.length === 0,
    violations,
  };
}

// Exact Kuhn augmenting-path matching for distinct witness assignment, matching
// src/ledger/quorum.rs::match_distinct_witnesses.
function merciMatchDistinctWitnesses(candidates) {
  const k = candidates.length;
  if (k === 0) return { ok: true, assigned: [] };
  const rhsMap = new Map();
  const rhsEntries = [];
  for (const list of candidates) {
    for (const idx of list) {
      if (!rhsMap.has(idx)) {
        rhsMap.set(idx, rhsEntries.length);
        rhsEntries.push(idx);
      }
    }
  }
  const adj = candidates.map((list) => list.map((idx) => rhsMap.get(idx)));
  const matchRight = new Array(rhsEntries.length).fill(-1);
  const matchLeft = new Array(k).fill(-1);
  const visited = new Array(rhsEntries.length).fill(false);

  const tryAugment = (u) => {
    for (const v of adj[u]) {
      if (visited[v]) continue;
      visited[v] = true;
      if (matchRight[v] === -1 || tryAugment(matchRight[v])) {
        matchRight[v] = u;
        matchLeft[u] = v;
        return true;
      }
    }
    return false;
  };

  let matchedCount = 0;
  for (let u = 0; u < k; u++) {
    visited.fill(false);
    if (tryAugment(u)) matchedCount += 1;
  }
  if (matchedCount === k) {
    return { ok: true, assigned: matchLeft.map((v) => rhsEntries[v]) };
  }
  return { ok: false, maxMatched: matchedCount };
}

// Evaluates a normalized quorum policy over already Merkle-verified entries
// `[{ index, run_id, receipt }]`, matching src/ledger/quorum.rs::evaluate_snapshot_quorum.
function merciEvaluateVerifiedEntriesQuorum(verifiedEntries, policy, consistencyVerified) {
  const norm = merciValidateQuorumPolicy(policy);
  if (!norm) return { ok: false, error: "invalid quorum policy" };
  if (norm.require_consistency && !consistencyVerified) {
    return {
      ok: true,
      admitted: false,
      reason: "quorum policy requires verified append-only consistency",
    };
  }
  const has = (obj, k) => Object.prototype.hasOwnProperty.call(obj, k);
  const k = norm.obligations.length;
  const cap = norm.require_distinct_runs ? k : 1;
  const obPolicies = norm.obligations.map(merciObligationToAuditPolicy);
  const groupMap = new Map();
  const groups = [];

  for (let pos = verifiedEntries.length - 1; pos >= 0; pos--) {
    const item = verifiedEntries[pos];
    const r = item.receipt;
    if (has(norm, "candidate_tree") && r.candidate_tree !== norm.candidate_tree) continue;
    if (has(norm, "base_head") && r.base_head !== norm.base_head) continue;
    const key = [
      r.candidate_tree,
      norm.require_same_base_head ? r.base_head : "",
      norm.require_same_manifest ? r.manifest_sha256 : "",
    ].join("\0");
    let groupIdx = groupMap.get(key);
    if (groupIdx === undefined) {
      groupIdx = groups.length;
      groupMap.set(key, groupIdx);
      groups.push({
        candidate_tree: r.candidate_tree,
        candidates: Array.from({ length: k }, () => []),
      });
    }
    const group = groups[groupIdx];
    for (let obIdx = 0; obIdx < k; obIdx++) {
      if (group.candidates[obIdx].length >= cap) continue;
      const ev = merciEvaluatePolicy(obPolicies[obIdx], r, false);
      if (ev.ok && ev.admitted) group.candidates[obIdx].push(pos);
    }
  }

  for (const group of groups) {
    if (group.candidates.some((c) => c.length === 0)) continue;
    if (norm.require_distinct_runs) {
      const m = merciMatchDistinctWitnesses(group.candidates);
      if (m.ok) {
        return {
          ok: true,
          admitted: true,
          candidate_tree: group.candidate_tree,
          witnesses: norm.obligations.map((ob, i) => {
            const picked = verifiedEntries[m.assigned[i]];
            return { obligation_id: ob.id, index: picked.index, run_id: picked.run_id };
          }),
        };
      }
    } else {
      return {
        ok: true,
        admitted: true,
        candidate_tree: group.candidate_tree,
        witnesses: norm.obligations.map((ob, i) => {
          const picked = verifiedEntries[group.candidates[i][0]];
          return { obligation_id: ob.id, index: picked.index, run_id: picked.run_id };
        }),
      };
    }
  }
  return { ok: true, admitted: false, reason: "no subject group satisfies quorum policy" };
}

function merciText(value) {
  return typeof value === "string" && value.length > 0 && value.length <= MERCI_MAX_TEXT;
}

// What a run keeps of a status document: enough to say what changed, at a
// fraction of the size. Throws on anything that is not a status document.
function merciSnapshot(status) {
  const fail = (what) => {
    throw new Error(`not a merci status document: ${what}`);
  };
  const text = (value, what) => (merciText(value) ? value : fail(what));
  const list = (value, what) => (Array.isArray(value) ? value : fail(what));
  const record = (value, what) => (value && typeof value === "object" ? value : fail(what));
  record(status, "not an object");
  if (status.schema !== MERCI_STATUS_SCHEMA) fail(`schema ${String(status.schema)}`);
  const project = text(status.project, "project");
  if (!MERCI_PROJECT.test(project)) fail("project");
  return {
    project,
    revision: text(status.revision, "revision"),
    claims: list(status.claims, "claims").map((claim) => {
      record(claim, "claim");
      if (!MERCI_CLAIM_ORDER.includes(claim.status)) fail("claim status");
      return [text(claim.id, "claim id"), claim.status];
    }),
    evidence: list(status.evidence, "evidence").map((check) => {
      record(check, "check");
      if (!MERCI_VERDICTS.includes(check.verdict)) fail("verdict");
      if (!MERCI_FRESHNESS.includes(check.freshness)) fail("freshness");
      return [text(check.id, "check id"), check.verdict, check.freshness];
    }),
    sorry: list(status.sorry, "sorry").map((site) => {
      record(site, "sorry");
      const where = site.declaration !== undefined
        ? text(site.declaration, "declaration")
        : `${text(site.module, "module")}:${Number(site.line)}:${Number(site.column)}`;
      return `${text(site.evidence, "sorry check")} ${where}`;
    }),
    files: list(status.files, "files").map((file) => {
      record(file, "file");
      return [text(file.path, "path"), text(file.sha256, "sha256")];
    }),
  };
}

// The shape `merciSnapshot` produces, checked again on what storage returns.
function merciValidSnapshot(snapshot) {
  const rows = (value, check) => Array.isArray(value) && value.every((row) => Array.isArray(row) && check(row));
  return Boolean(snapshot) && typeof snapshot === "object" &&
    merciText(snapshot.project) && MERCI_PROJECT.test(snapshot.project) && merciText(snapshot.revision) &&
    rows(snapshot.claims, ([id, status]) => merciText(id) && MERCI_CLAIM_ORDER.includes(status)) &&
    rows(snapshot.evidence, ([id, verdict, fresh]) =>
      merciText(id) && MERCI_VERDICTS.includes(verdict) && MERCI_FRESHNESS.includes(fresh)) &&
    Array.isArray(snapshot.sorry) && snapshot.sorry.every(merciText) &&
    rows(snapshot.files, ([path, sha]) => merciText(path) && merciText(sha));
}

function merciValidRun(run) {
  return Boolean(run) && typeof run === "object" && typeof run.id === "string" && MERCI_RUN_ID.test(run.id) &&
    Number.isFinite(run.seen) && (run.source === "site" || run.source === "import") &&
    merciValidSnapshot(run.snapshot);
}

/** A check's standing as one comparable string, such as `pass, current`. */
function merciCheckState(row) {
  return row[1] === null ? row[2] : `${row[1]}, ${row[2]}`;
}

// What changed from one snapshot to the next. A claim that weakens or
// disappears, a check that stops passing, or a new sorry is a regression.
function merciDiff(before, after) {
  const rank = (status) => MERCI_CLAIM_ORDER.indexOf(status);
  const pairs = (old, now, value) => {
    const was = new Map(old.map((row) => [row[0], value(row)]));
    const is = new Map(now.map((row) => [row[0], value(row)]));
    const out = [];
    for (const [id, next] of is) {
      if (was.get(id) !== next) out.push({ id, before: was.has(id) ? was.get(id) : null, after: next });
    }
    for (const [id, prev] of was) if (!is.has(id)) out.push({ id, before: prev, after: null });
    return out.sort((x, y) => (x.id < y.id ? -1 : x.id > y.id ? 1 : 0));
  };
  const claims = pairs(before.claims, after.claims, (row) => row[1]);
  const evidence = pairs(before.evidence, after.evidence, merciCheckState);
  const files = pairs(before.files, after.files, (row) => row[1]);
  const had = new Set(before.sorry);
  const has = new Set(after.sorry);
  const sorry = {
    added: after.sorry.filter((site) => !had.has(site)),
    removed: before.sorry.filter((site) => !has.has(site)),
  };
  const revision = before.revision === after.revision ? null : { before: before.revision, after: after.revision };
  const regressed = claims.some((c) => c.after === null || (c.before !== null && rank(c.after) < rank(c.before))) ||
    evidence.some((e) => e.before === MERCI_HOLDS && e.after !== MERCI_HOLDS) ||
    sorry.added.length > 0;
  const improved = claims.some((c) => c.before !== null && c.after !== null && rank(c.after) > rank(c.before)) ||
    evidence.some((e) => e.after === MERCI_HOLDS && e.before !== MERCI_HOLDS) ||
    sorry.removed.length > 0;
  const empty = revision === null && claims.length + evidence.length + files.length +
    sorry.added.length + sorry.removed.length === 0;
  return { revision, claims, evidence, files, sorry, regressed, improved, empty };
}

// Tenants and their runs in a Storage such as localStorage. Reads tolerate a
// missing, blocked, or corrupted store and return what is valid; writes
// report failure instead of throwing. Runs are kept per tenant and project,
// oldest first, at most MERCI_MAX_RUNS; a full store keeps the newest.
function merciStore(storage) {
  const PREFIX = "merci/v1";
  const LOCAL = { id: "local", name: "This browser" };
  const read = (key) => {
    try {
      const raw = storage ? storage.getItem(key) : null;
      return raw === null ? undefined : JSON.parse(raw);
    } catch {
      return undefined;
    }
  };
  const write = (key, value) => {
    try {
      if (!storage) return false;
      storage.setItem(key, JSON.stringify(value));
      return true;
    } catch {
      return false;
    }
  };
  const runsKey = (tenant, project) => `${PREFIX}/tenants/${tenant}/projects/${project}/runs`;
  const usable = (tenant, project) => typeof tenant === "string" && MERCI_TENANT.test(tenant) &&
    typeof project === "string" && MERCI_PROJECT.test(project);

  function tenants() {
    const stored = read(`${PREFIX}/tenants`);
    const named = Array.isArray(stored)
      ? stored.filter((tenant) => tenant && typeof tenant === "object" && typeof tenant.id === "string" &&
        MERCI_TENANT.test(tenant.id) && tenant.id !== LOCAL.id &&
        typeof tenant.name === "string" && tenant.name.length > 0 && tenant.name.length <= 80)
      : [];
    return [LOCAL, ...named];
  }

  function addTenant(name) {
    const clean = String(name).trim().slice(0, 80);
    if (!clean) return null;
    const base = merciFold(clean).replace(/[^a-z0-9]+/g, "-").replace(/^-+|-+$/g, "").slice(0, 32) || "tenant";
    const all = tenants();
    const taken = new Set(all.map((tenant) => tenant.id));
    let id = base;
    for (let n = 2; taken.has(id); n += 1) id = `${base}-${n}`;
    return write(`${PREFIX}/tenants`, [...all.slice(1), { id, name: clean }]) ? id : null;
  }

  function current() {
    const id = read(`${PREFIX}/tenant`);
    return tenants().some((tenant) => tenant.id === id) ? id : LOCAL.id;
  }

  function select(id) {
    return tenants().some((tenant) => tenant.id === id) && write(`${PREFIX}/tenant`, id);
  }

  function runs(tenant, project) {
    if (!usable(tenant, project)) return [];
    const stored = read(runsKey(tenant, project));
    return Array.isArray(stored)
      ? stored.filter((run) => merciValidRun(run) && run.snapshot.project === project)
        .sort((a, b) => a.seen - b.seen)
      : [];
  }

  function add(tenant, project, run) {
    if (!usable(tenant, project) || !merciValidRun(run) || run.snapshot.project !== project) {
      return { added: false, stored: false, dropped: 0 };
    }
    const list = runs(tenant, project);
    if (list.some((item) => item.id === run.id)) return { added: false, stored: true, dropped: 0 };
    list.push(run);
    list.sort((a, b) => a.seen - b.seen);
    let kept = list.slice(Math.max(0, list.length - MERCI_MAX_RUNS));
    while (!write(runsKey(tenant, project), kept)) {
      if (kept.length <= 1) return { added: false, stored: false, dropped: 0 };
      kept = kept.slice(Math.floor(kept.length / 2));
    }
    return { added: kept.includes(run), stored: true, dropped: list.length - kept.length };
  }

  function remove(tenant, project, id) {
    const list = runs(tenant, project);
    const kept = list.filter((run) => run.id !== id);
    return kept.length < list.length && write(runsKey(tenant, project), kept);
  }

  return { tenants, addTenant, current, select, runs, add, remove };
}

// Runs one change to stored tenants or runs at a time across this browser's
// tabs: each change reads a whole list and writes it back, so two at once
// would lose one. `locks` is `navigator.locks`; without Web Locks the change
// runs directly.
const MERCI_THEME_KEY = "lupum.theme";
const MERCI_THEME_COLOR_LIGHT = "#f4f1e9";
const MERCI_THEME_COLOR_DARK = "#121619";

function merciResolveTheme(stored, prefersDark) {
  if (stored === "dark" || stored === "light") return stored;
  return prefersDark ? "dark" : "light";
}

function merciLocked(locks, change) {
  return locks && typeof locks.request === "function"
    ? locks.request("merci/v1", { mode: "exclusive" }, change)
    : Promise.resolve().then(change);
}

(() => {
  "use strict";
  if (typeof document === "undefined") return;

  function initTheme() {
    const root = document.documentElement;
    const canAttr =
      root &&
      typeof root.getAttribute === "function" &&
      typeof root.setAttribute === "function" &&
      typeof root.removeAttribute === "function";
    const mq =
      typeof window !== "undefined" && typeof window.matchMedia === "function"
        ? window.matchMedia("(prefers-color-scheme: dark)")
        : null;
    const readStored = () => {
      try {
        if (typeof localStorage !== "undefined" && typeof localStorage.getItem === "function") {
          const v = localStorage.getItem(MERCI_THEME_KEY);
          return v === "dark" || v === "light" ? v : null;
        }
      } catch {
        // Ignore blocked storage in restricted browser contexts.
      }
      return null;
    };
    const effective = () => {
      const explicit = canAttr ? root.getAttribute("data-theme") : null;
      const stored = explicit === "dark" || explicit === "light" ? explicit : readStored();
      return merciResolveTheme(stored, Boolean(mq && mq.matches));
    };
    const btn =
      typeof document.getElementById === "function"
        ? document.getElementById("theme-toggle")
        : null;
    const syncChrome = (theme) => {
      const isDark = theme === "dark";
      const meta =
        typeof document.querySelector === "function"
          ? document.querySelector('meta[name="theme-color"]')
          : null;
      if (meta && typeof meta.setAttribute === "function") {
        meta.setAttribute("content", isDark ? MERCI_THEME_COLOR_DARK : MERCI_THEME_COLOR_LIGHT);
      }
      if (btn) {
        btn.hidden = false;
        btn.textContent = isDark ? "Light" : "Dark";
        if (typeof btn.setAttribute === "function") {
          btn.setAttribute("aria-pressed", isDark ? "true" : "false");
          btn.setAttribute("aria-label", isDark ? "Switch to light theme" : "Switch to dark theme");
        }
      }
    };
    const applyTheme = (theme, persist) => {
      if (canAttr) {
        if (theme === "dark" || theme === "light") {
          root.setAttribute("data-theme", theme);
        } else {
          root.removeAttribute("data-theme");
        }
      }
      if (persist && (theme === "dark" || theme === "light")) {
        try {
          if (typeof localStorage !== "undefined" && typeof localStorage.setItem === "function") {
            localStorage.setItem(MERCI_THEME_KEY, theme);
          }
        } catch {
          // Ignore blocked storage in restricted browser contexts.
        }
      }
      syncChrome(theme === "dark" || theme === "light" ? theme : effective());
    };

    const initialStored = readStored();
    if (initialStored && canAttr) root.setAttribute("data-theme", initialStored);
    syncChrome(effective());

    if (btn && typeof btn.addEventListener === "function") {
      btn.addEventListener("click", () => {
        applyTheme(effective() === "dark" ? "light" : "dark", true);
      });
    }
    if (typeof window !== "undefined" && typeof window.addEventListener === "function") {
      window.addEventListener("storage", (ev) => {
        if (ev && ev.key === MERCI_THEME_KEY) {
          applyTheme(
            ev.newValue === "dark" || ev.newValue === "light" ? ev.newValue : null,
            false
          );
        }
      });
    }
    if (mq && typeof mq.addEventListener === "function") {
      mq.addEventListener("change", () => {
        if (!readStored()) syncChrome(effective());
      });
    }
  }
  initTheme();

  const input = document.getElementById("q");
  if (!input) return;
  input.hidden = false;
  const found = document.getElementById("found");
  const top = document.getElementById("top");
  const marking = typeof CSS !== "undefined" && "highlights" in CSS && typeof Highlight === "function";
  const MAX_RANGES = 4000;
  let groups = [];
  let rows = [];
  let tallies = [];
  let saved = null;

  // Rows and tallies are read again whenever script adds some.
  function reindex() {
    groups = [...document.querySelectorAll(".group")];
    rows = [...document.querySelectorAll(".row")].map((el) => {
      const summary = el.tagName === "DETAILS" ? el.querySelector(":scope > summary") : el;
      return {
        el,
        group: el.closest(".group")?.id ?? "",
        tokens: new Set((el.dataset.is || "").split(" ").filter(Boolean)),
        text: merciFold(el.textContent),
        head: merciFold(summary.textContent),
      };
    });
    tallies = [...document.querySelectorAll(".tally[data-is]")];
  }

  function parse(query) {
    const words = { terms: [], tokens: [], groups: [] };
    for (const word of merciFold(query).split(/\s+/).filter(Boolean)) {
      if (word.startsWith("is:") && word.length > 3) words.tokens.push(word.slice(3));
      else if (word.startsWith("in:") && word.length > 3) words.groups.push(word.slice(3));
      else words.terms.push(word);
    }
    return words;
  }

  function matches(row, q) {
    return (q.groups.length === 0 || q.groups.includes(row.group)) &&
      q.tokens.every((token) => row.tokens.has(token)) &&
      q.terms.every((term) => row.text.includes(term));
  }

  function ranges(root, terms, out) {
    const walker = document.createTreeWalker(root, NodeFilter.SHOW_TEXT);
    for (let node = walker.nextNode(); node && out.length < MAX_RANGES; node = walker.nextNode()) {
      const text = merciFold(node.data);
      for (const term of terms) {
        for (let at = text.indexOf(term); at >= 0 && out.length < MAX_RANGES; at = text.indexOf(term, at + term.length)) {
          const range = new Range();
          range.setStart(node, at);
          range.setEnd(node, at + term.length);
          out.push(range);
        }
      }
    }
  }

  function query(tally) {
    return `in:${tally.dataset.in} is:${tally.dataset.is}`;
  }

  function recount(active) {
    for (const tally of tallies) {
      const count = rows.filter((row) => row.group === tally.dataset.in &&
        row.tokens.has(tally.dataset.is) && (!active || !row.el.hidden)).length;
      tally.querySelector("b").textContent = String(count);
      tally.querySelector(".noun").textContent = count === 1 ? tally.dataset.one : tally.dataset.many;
      tally.classList.toggle("zero", active && count === 0);
      tally.classList.toggle("on", input.value.trim() === query(tally));
    }
  }

  function apply() {
    const q = parse(input.value);
    const active = q.terms.length + q.tokens.length + q.groups.length > 0;
    if (active && !saved) {
      saved = new Map([...document.querySelectorAll("details")].map((el) => [el, el.open]));
    }
    for (const el of document.querySelectorAll(".unit.hit")) el.classList.remove("hit");
    const hits = [];
    for (const row of rows) {
      const ok = !active || matches(row, q);
      row.el.hidden = !ok;
      if (active && ok) hits.push(row);
    }
    for (const group of groups) {
      const mine = rows.filter((row) => row.group === group.id);
      const shown = mine.filter((row) => !row.el.hidden).length;
      const count = group.querySelector(":scope > summary .count");
      if (count) count.textContent = active ? `${shown} of ${mine.length}` : String(mine.length);
      group.classList.toggle("empty", active && shown === 0);
      if (active) group.open = shown > 0;
    }
    if (!active && saved) {
      for (const [el, open] of saved) if (el.isConnected) el.open = open;
      saved = null;
    }
    const marked = [];
    if (active && q.terms.length > 0) {
      for (const row of hits) {
        if (row.el.tagName === "DETAILS" && !q.terms.every((term) => row.head.includes(term))) {
          row.el.open = true;
        }
        for (const unit of row.el.querySelectorAll(".unit")) {
          const text = merciFold(unit.textContent);
          if (q.terms.some((term) => text.includes(term))) unit.classList.add("hit");
        }
        if (row.el.classList.contains("unit") && q.terms.some((term) => row.head.includes(term))) {
          row.el.classList.add("hit");
        }
        if (marking) ranges(row.el, q.terms, marked);
      }
    } else if (active && hits.length <= 3) {
      for (const row of hits) if (row.el.tagName === "DETAILS") row.el.open = true;
    }
    if (marking) CSS.highlights.set("merci", new Highlight(...marked));
    recount(active);
    found.textContent = active ? `${hits.length} ${hits.length === 1 ? "row" : "rows"}` : "";
  }

  let pending = 0;
  input.addEventListener("input", () => {
    cancelAnimationFrame(pending);
    pending = requestAnimationFrame(apply);
  });
  input.addEventListener("keydown", (event) => {
    if (event.key === "Escape") {
      input.value = "";
      apply();
      input.blur();
    }
  });
  document.addEventListener("keydown", (event) => {
    const target = event.target;
    const typing = target instanceof HTMLInputElement || target instanceof HTMLTextAreaElement ||
      target instanceof HTMLSelectElement || target.isContentEditable;
    if (event.key === "/" && !typing && !event.metaKey && !event.ctrlKey && !event.altKey) {
      event.preventDefault();
      input.focus();
      input.select();
    }
  });

  function reveal(id) {
    const el = id && document.getElementById(id);
    if (!el) return;
    if (el.hidden || el.closest("[hidden]")) {
      input.value = "";
      apply();
    }
    for (let at = el; at; at = at.parentElement) if (at.tagName === "DETAILS") at.open = true;
    el.scrollIntoView({ block: "start" });
    const line = el.tagName === "DETAILS" ? el.querySelector(":scope > summary") : el;
    line.classList.remove("flash");
    void line.offsetWidth;
    line.classList.add("flash");
  }
  function fromHash() {
    try {
      reveal(decodeURIComponent(location.hash.slice(1)));
    } catch {
      // A malformed hash names nothing.
    }
  }
  window.addEventListener("hashchange", fromHash);
  document.addEventListener("click", (event) => {
    const tally = event.target.closest?.(".tally[data-is]");
    if (tally) {
      event.preventDefault();
      input.value = input.value.trim() === query(tally) ? "" : query(tally);
      apply();
      const group = document.getElementById(tally.dataset.in);
      if (group && input.value) group.scrollIntoView({ block: "start" });
      return;
    }
    const link = event.target.closest?.("a[href^='#']");
    if (link && link.getAttribute("href") === location.hash) {
      event.preventDefault();
      fromHash();
    }
    const hash = event.target.closest?.(".hash[data-full]");
    if (hash && navigator.clipboard) {
      navigator.clipboard.writeText(hash.dataset.full).then(
        () => { found.textContent = "copied"; setTimeout(() => { if (found.textContent === "copied") apply(); }, 1200); },
        () => {},
      );
    }
  });

  // Rows land below the sticky header when scrolled to.
  const offset = () => document.documentElement.style.setProperty("--top", `${top.offsetHeight + 8}px`);
  offset();
  if (typeof ResizeObserver === "function") new ResizeObserver(offset).observe(top);

  reindex();
  recount(false);
  fromHash();

  // Every value shown here came from storage or an imported file, so it is
  // set as text, never parsed as markup.
  function el(tag, attributes = {}, ...children) {
    const node = document.createElement(tag);
    for (const [name, value] of Object.entries(attributes)) {
      if (value !== undefined && value !== null && value !== false) node.setAttribute(name, value === true ? "" : value);
    }
    for (const child of children.flat()) {
      if (child !== null && child !== undefined) node.append(child);
    }
    return node;
  }

  const MARKS = { supported: "holds", suspended: "pending", open: "gap", "model-only": "partial", unsupported: "fails" };
  const mark = (status) => el("span", { class: `mark m-${MARKS[status] ?? "pending"}`, "aria-hidden": "true" });
  const standing = (status) => (status === null
    ? el("span", { class: "none" }, "absent")
    : el("span", { class: "brief" }, mark(status), status.replace("-", " ")));
  const when = (ms) => {
    const date = new Date(ms);
    const two = (n) => String(n).padStart(2, "0");
    return `${date.getFullYear()}-${two(date.getMonth() + 1)}-${two(date.getDate())} ${two(date.getHours())}:${two(date.getMinutes())}`;
  };
  const plural = (n, one, many) => `${n} ${n === 1 ? one : many}`;

  async function digest(text) {
    const bytes = await crypto.subtle.digest("SHA-256", new TextEncoder().encode(text));
    return [...new Uint8Array(bytes)].map((byte) => byte.toString(16).padStart(2, "0")).join("");
  }

  function storage() {
    try {
      return window.localStorage;
    } catch {
      return null;
    }
  }

  // `expected` is the digest of the status document this page was built
  // with; only that exact document is recorded as this build's run.
  async function runs(project, expected) {
    if (!MERCI_PROJECT.test(project)) return;
    const store = merciStore(storage());
    const locks = typeof navigator !== "undefined" ? navigator.locks : undefined;
    // The tenant this page shows and acts for. Another tab choosing another
    // tenant changes what new pages open with, never this one.
    let active = store.current();
    const tenantOf = () => (store.tenants().some((item) => item.id === active) ? active : "local");
    const hashing = typeof crypto !== "undefined" && crypto.subtle;
    const note = el("span", { class: "note", role: "status" });
    const say = (text) => { note.textContent = text; };

    const picker = el("select", { "aria-label": "Tenant" });
    const name = el("input", { type: "text", maxlength: "80", placeholder: "Tenant name", "aria-label": "Tenant name" });
    const create = el("form", { class: "inline", hidden: true }, name,
      el("button", { type: "submit" }, "Create"),
      el("button", { type: "button", class: "quiet", "data-cancel": "" }, "Cancel"));
    const open = el("button", { type: "button" }, "New tenant");
    const files = el("input", { type: "file", accept: ".json,application/json", multiple: true });
    const bar = el("div", { class: "runbar" },
      el("label", { class: "field" }, el("span", { class: "k" }, "tenant"), picker),
      open, create,
      el("label", { class: "button" }, "Import status.json", files),
      note);
    const count = el("span", { class: "count" }, "0");
    const list = el("div", { class: "runs" });
    const group = el("details", { class: "group", id: "runs" },
      el("summary", {}, el("h2", {}, "Runs"), count),
      el("div", { class: "rows" }, bar,
        el("div", { class: "cols head c-run", "aria-hidden": "true" },
          el("span"), el("span", {}, "revision"), el("span", {}, "recorded"), el("span", {}, "changes"), el("span", {}, "source")),
        list));
    const anchor = document.getElementById("move") ?? document.getElementById("claims");
    if (anchor) anchor.after(group);
    else document.querySelector("main").prepend(group);

    function render() {
      const tenant = tenantOf();
      picker.replaceChildren(...store.tenants().map((item) =>
        el("option", { value: item.id, selected: item.id === tenant }, item.name)));
      const history = store.runs(tenant, project);
      count.textContent = String(history.length);
      const items = history.map((run, index) => {
        const diff = index === 0 ? null : merciDiff(history[index - 1].snapshot, run.snapshot);
        return row(tenant, run, diff, index === history.length - 1);
      });
      list.replaceChildren(...items.reverse());
      if (history.length === 0) {
        list.append(el("p", { class: "none empty-runs" }, hashing
          ? "No runs yet for this tenant. Serve the page over HTTP, or import status.json files."
          : "Runs need a secure context (https or localhost) to fingerprint status.json."));
      }
      header(history);
      reindex();
      apply();
      // The group did not exist when the page first read its hash.
      if (location.hash.startsWith("#run")) fromHash();
    }

    function row(tenant, run, diff, latest) {
      const tokens = ["run", run.source];
      if (latest) tokens.push("latest");
      let changes;
      if (diff === null) {
        tokens.push("first");
        changes = el("span", { class: "none" }, "first run");
      } else if (diff.empty) {
        tokens.push("unchanged");
        changes = el("span", { class: "none" }, "no change");
      } else {
        if (diff.regressed) tokens.push("regressed");
        if (diff.improved) tokens.push("improved");
        const parts = [];
        if (diff.claims.length) parts.push(plural(diff.claims.length, "claim", "claims"));
        if (diff.evidence.length) parts.push(plural(diff.evidence.length, "check", "checks"));
        if (diff.sorry.added.length) parts.push(`sorry +${diff.sorry.added.length}`);
        if (diff.sorry.removed.length) parts.push(`sorry -${diff.sorry.removed.length}`);
        if (diff.files.length) parts.push(plural(diff.files.length, "file", "files"));
        changes = el("span", { class: "list" },
          diff.regressed ? el("span", { class: "worse" }, "regressed") : null,
          diff.improved ? el("span", { class: "better" }, "improved") : null,
          el("span", {}, parts.join(", ") || "revision only"));
      }
      const id = `run-${run.id.slice(0, 16)}`;
      const summary = el("summary", { class: "cols unit c-run" },
        // A run is marked by the direction of its change: a regression fails,
        // an improvement holds, and no change or a first run is unmarked.
        diff === null || diff.empty
          ? el("span", { class: "mark", "aria-hidden": "true" })
          : mark(diff.regressed ? "unsupported" : diff.improved ? "supported" : "suspended"),
        el("code", { class: "id", title: run.snapshot.revision }, run.snapshot.revision.slice(0, 12)),
        el("span", {}, when(run.seen)),
        changes,
        el("span", { class: "state" }, run.source === "site" ? "this site" : "imported"));
      const facts = el("dl", { class: "facts" });
      const fact = (label, ...value) => facts.append(el("dt", {}, label), el("dd", {}, ...value));
      fact("run", el("code", { class: "hash", "data-full": run.id, title: `sha256 ${run.id}` }, run.id.slice(0, 12)));
      if (diff && diff.revision) {
        fact("revision", el("span", { class: "line" }, el("code", {}, diff.revision.before.slice(0, 12)),
          el("span", { class: "k" }, "to"), el("code", {}, diff.revision.after.slice(0, 12))));
      }
      if (diff && diff.claims.length) {
        fact("claims", el("span", { class: "list" }, diff.claims.map((change) =>
          el("span", { class: "unit line" }, el("a", { class: "ref", href: `#claim-${change.id}` }, el("code", {}, change.id)),
            standing(change.before), el("span", { class: "k" }, "to"), standing(change.after)))));
      }
      if (diff && diff.evidence.length) {
        fact("checks", el("span", { class: "list" }, diff.evidence.map((change) =>
          el("span", { class: "unit line" }, el("a", { class: "ref", href: `#evidence-${change.id}` }, el("code", {}, change.id)),
            el("span", { class: "brief" }, change.before ?? "absent"), el("span", { class: "k" }, "to"),
            el("span", { class: "brief" }, change.after ?? "absent")))));
      }
      if (diff && diff.sorry.added.length) {
        fact("new sorry", el("span", { class: "list" }, diff.sorry.added.map((site) => el("code", { class: "unit" }, site))));
      }
      if (diff && diff.sorry.removed.length) {
        fact("closed sorry", el("span", { class: "list" }, diff.sorry.removed.map((site) => el("code", { class: "unit" }, site))));
      }
      if (diff && diff.files.length) {
        fact("files", el("span", { class: "list" }, diff.files.map((change) => el("code", { class: "unit" }, change.id))));
      }
      fact("standing", el("span", { class: "list" },
        MERCI_CLAIM_ORDER.slice().reverse().map((status) => {
          const n = run.snapshot.claims.filter(([, s]) => s === status).length;
          return n ? el("span", { class: "brief" }, mark(status), `${n} ${status.replace("-", " ")}`) : null;
        }),
        el("span", { class: "brief" }, `${run.snapshot.sorry.length} sorry`)));
      const removal = el("button", { type: "button", class: "quiet" }, "Remove run");
      removal.addEventListener("click", async () => {
        if (removal.dataset.armed !== "yes") {
          removal.dataset.armed = "yes";
          removal.textContent = "Remove from this tenant";
          return;
        }
        if (await merciLocked(locks, () => store.remove(tenant, project, run.id))) render();
        else say("This browser refused to change its storage.");
      });
      fact("", removal);
      return el("details", { class: "row", id, "data-is": tokens.join(" ") }, summary, el("div", { class: "body" }, facts));
    }

    // The header counts regressed runs among what needs attention; the
    // group itself counts all runs.
    function header(history) {
      for (const old of document.querySelectorAll(".tally[data-in='runs']")) old.remove();
      const nav = document.querySelector(".status");
      if (!nav || history.length === 0) return;
      const tally = (token, one, many, state, markClass, attention) => el("a",
        { class: `tally${attention ? " attention" : ""}`, href: "#runs", "data-in": "runs", "data-is": token, "data-one": one, "data-many": many },
        el("span", { class: `mark ${markClass}`, "aria-hidden": "true" }), el("b", {}, "0"), " ",
        el("span", { class: "noun" }, many), ` ${state}`);
      const regressed = history.some((run, index) => index > 0 && merciDiff(history[index - 1].snapshot, run.snapshot).regressed);
      if (regressed) nav.prepend(tally("regressed", "run", "runs", "regressed", "m-gap", true));
    }

    // The tenant is fixed by the caller before its first await, so switching
    // tenants while a run is fingerprinted cannot move it.
    async function record(tenant, text, source, seen, build = null) {
      const snapshot = merciSnapshot(JSON.parse(text));
      if (snapshot.project !== project) return { skipped: `it describes ${snapshot.project}` };
      const id = await digest(text);
      if (build !== null && id !== build) return { skipped: "it is from another build of this page" };
      const run = { id, seen, source, snapshot };
      return merciLocked(locks, () => store.add(tenant, project, run));
    }

    picker.addEventListener("change", () => {
      active = picker.value;
      if (!store.select(active)) say("This browser refused to store the tenant choice.");
      render();
    });
    open.addEventListener("click", () => {
      create.hidden = false;
      open.hidden = true;
      name.focus();
    });
    create.addEventListener("click", (event) => {
      if (event.target.closest("[data-cancel]")) {
        create.hidden = true;
        open.hidden = false;
      }
    });
    create.addEventListener("submit", async (event) => {
      event.preventDefault();
      const id = await merciLocked(locks, () => store.addTenant(name.value));
      if (id === null) {
        say(name.value.trim() ? "This browser refused to store the tenant." : "Name the tenant first.");
        return;
      }
      active = id;
      store.select(id);
      name.value = "";
      create.hidden = true;
      open.hidden = false;
      say(`Created tenant ${id}.`);
      render();
    });
    files.addEventListener("change", async () => {
      if (!hashing) {
        say("Importing needs a secure context (https or localhost).");
        return;
      }
      const tenant = tenantOf();
      let added = 0;
      const skipped = [];
      for (const file of files.files) {
        try {
          if (file.size > 8 * 1024 * 1024) throw new Error("larger than 8 MiB");
          const result = await record(tenant, await file.text(), "import", file.lastModified || Date.now());
          if (result.skipped) skipped.push(`${file.name}: ${result.skipped}`);
          else if (!result.stored) skipped.push(`${file.name}: storage refused it`);
          else if (result.added) added += 1;
          else skipped.push(`${file.name}: already recorded`);
        } catch (error) {
          skipped.push(`${file.name}: ${error.message}`);
        }
      }
      files.value = "";
      say(`Imported ${plural(added, "run", "runs")}${skipped.length ? `; skipped ${skipped.join("; ")}` : ""}.`);
      render();
    });

    render();
    if (!hashing) return;
    if (!MERCI_RUN_ID.test(expected)) {
      say("This page names no status document, so this build was not recorded.");
      return;
    }
    const tenant = tenantOf();
    try {
      const response = await fetch("status.json", { cache: "no-cache" });
      if (!response.ok) throw new Error(`status.json: HTTP ${response.status}`);
      const result = await record(tenant, await response.text(), "site", Date.now(), expected);
      if (result.skipped) {
        say(`This build was not recorded: status.json ${result.skipped}.`);
        return;
      }
      if (result.added && result.dropped) say(`Recorded this build; dropped the ${plural(result.dropped, "oldest run", "oldest runs")}.`);
      else if (!result.stored) say("This browser refused to store this build's run.");
      if (result.added) render();
    } catch (error) {
      say(`This build was not recorded: ${error.message}.`);
    }
  }

  function ledgerVerify(main) {
    const bar = main.querySelector("[data-ledger-verify]");
    if (!bar) return;
    bar.hidden = false;
    const button = bar.querySelector("[data-ledger-run]");
    const pinInput = bar.querySelector("[data-ledger-pin]");
    const pinTreeInput = bar.querySelector("[data-ledger-pin-tree]");
    const policyFileInput = bar.querySelector("[data-ledger-policy-file]");
    const policyClearBtn = bar.querySelector("[data-ledger-policy-clear]");
    const statusEl = bar.querySelector("[data-ledger-status]");
    const hasWebCrypto = Boolean(globalThis.crypto && globalThis.crypto.subtle);
    let runSeq = 0;
    let activeAbort = null;
    let policyLoadSeq = 0;
    let policyLoadState = "idle"; // "idle" | "loading" | "error"
    let uploadedPolicy = null;
    let uploadedPolicyName = "";

    const abortInFlight = () => {
      if (activeAbort) {
        activeAbort.abort();
        activeAbort = null;
      }
    };
    const say = (text, isError = false) => {
      statusEl.textContent = text;
      statusEl.className = isError ? "note worse" : "note";
    };
    const clearBadges = () => {
      for (const badge of main.querySelectorAll("[data-verify-entry]")) {
        badge.textContent = "";
        badge.className = "verify-badge";
      }
    };
    const setBadge = (index, state) => {
      const badge = main.querySelector(`[data-verify-entry="${index}"]`);
      if (!badge) return;
      if (state === "ok") {
        badge.textContent = "verified";
        badge.className = "verify-badge ok";
      } else if (state === "admitted") {
        badge.textContent = "verified / admitted";
        badge.className = "verify-badge ok";
      } else if (state === "blocked") {
        badge.textContent = "verified / blocked";
        badge.className = "verify-badge warn";
      } else {
        badge.textContent = "FAILED";
        badge.className = "verify-badge bad";
      }
    };
    const resetInteractive = () => {
      runSeq += 1;
      abortInFlight();
      clearBadges();
      button.disabled = policyLoadState === "loading";
    };

    const run = async () => {
      if (policyLoadState === "loading") {
        clearBadges();
        say("Local policy file is still loading; wait for it to finish or click Clear policy.", true);
        return;
      }
      if (policyLoadState === "error") {
        clearBadges();
        say("Selected local policy failed to load; choose a valid policy.json or click Clear policy.", true);
        return;
      }
      const seq = ++runSeq;
      abortInFlight();
      const controller = typeof AbortController === "function" ? new AbortController() : null;
      activeAbort = controller;
      const signal = controller ? controller.signal : null;
      clearBadges();
      if (!hasWebCrypto) {
        say("Browser SHA-256 verification requires a secure context (https or localhost).", true);
        return;
      }
      const rawPin = pinInput ? pinInput.value.trim().toLowerCase() : "";
      if (rawPin && !merciIsHex64(rawPin)) {
        say("Pinned root must be 64 lowercase hex digits.", true);
        return;
      }
      const rawPinTree = pinTreeInput ? pinTreeInput.value.trim().toLowerCase() : "";
      if (rawPinTree && !merciIsGitOid(rawPinTree)) {
        say("Pinned candidate tree must be 40 or 64 lowercase hex digits.", true);
        return;
      }
      const expectedRoot = rawPin || (main.dataset.ledgerRoot ?? "");
      const expectedSizeRaw = main.dataset.ledgerSize ?? "";
      const expectedSize = /^\d+$/.test(expectedSizeRaw) ? Number(expectedSizeRaw) : NaN;
      const expectedJsonSha = main.dataset.ledgerJsonSha256 ?? "";
      if (!merciIsHex64(expectedJsonSha)) {
        say("Verification failed: missing or invalid ledger.json SHA-256 commitment in page metadata.", true);
        return;
      }
      const expectedJsonBytesRaw = main.dataset.ledgerJsonBytes ?? "";
      let ledgerMaxBytes = MERCI_MAX_LEDGER_JSON_BYTES;
      let expectedJsonBytes = null;
      if (expectedJsonBytesRaw !== "") {
        const parsedBytes = /^\d+$/.test(expectedJsonBytesRaw) ? Number(expectedJsonBytesRaw) : NaN;
        if (
          !Number.isSafeInteger(parsedBytes) ||
          parsedBytes <= 0 ||
          parsedBytes > MERCI_MAX_LEDGER_JSON_BYTES
        ) {
          say("Verification failed: invalid ledger.json byte length commitment in page metadata.", true);
          return;
        }
        expectedJsonBytes = parsedBytes;
        ledgerMaxBytes = parsedBytes;
      }
      if (!Number.isSafeInteger(expectedSize) || !merciIsHex64(expectedRoot)) {
        say("Verification failed: invalid ledger head metadata.", true);
        return;
      }
      const runUploadedPolicy = uploadedPolicy;
      const runUploadedPolicyName = uploadedPolicyName;
      button.disabled = true;
      say("Fetching ledger.json and verifying SHA-256 proofs...");
      try {
        const rawBytes = await merciFetchBoundedBytes("ledger.json", ledgerMaxBytes, signal);
        if (seq !== runSeq) return;
        if (expectedJsonBytes !== null && rawBytes.byteLength !== expectedJsonBytes) {
          throw new Error("ledger.json byte length does not match index.html commitment");
        }
        const actualSha = merciBytesToHex(await merciSha256(rawBytes));
        if (seq !== runSeq) return;
        if (actualSha !== expectedJsonSha) {
          throw new Error("ledger.json SHA-256 digest does not match index.html commitment");
        }
        const text = new TextDecoder("utf-8", { fatal: true, ignoreBOM: true }).decode(rawBytes);
        const doc = JSON.parse(text);
        if (
          !merciIsPlainObject(doc) ||
          !merciHasExactKeys(doc.head, MERCI_HEAD_KEYS) ||
          doc.head.size !== expectedSize ||
          doc.head.root !== expectedRoot
        ) {
          throw new Error("ledger head does not match pinned Merkle root");
        }
        let hasVerifiedConsistency = false;
        let consistencyLabel = "";
        const hasConProof = Object.prototype.hasOwnProperty.call(doc, "consistency");
        const hasEarlierHead = Object.prototype.hasOwnProperty.call(doc, "earlier_head");
        if (hasConProof) {
          const con = doc.consistency;
          const okCon =
            merciHasExactKeys(con, MERCI_CONSISTENCY_KEYS) &&
            con.schema === MERCI_CONSISTENCY_SCHEMA &&
            merciHasExactKeys(con.from, MERCI_HEAD_KEYS) &&
            merciHasExactKeys(con.to, MERCI_HEAD_KEYS) &&
            con.to.size === doc.head.size &&
            con.to.root === doc.head.root &&
            (await merciVerifyConsistency(con.from.size, con.to.size, con.from.root, con.to.root, con.proof));
          if (seq !== runSeq) return;
          if (!okCon) throw new Error("ledger consistency proof failed RFC 9162 verification");
          if (hasEarlierHead) {
            if (
              !merciHasExactKeys(doc.earlier_head, MERCI_HEAD_KEYS) ||
              doc.earlier_head.size !== con.from.size ||
              doc.earlier_head.root !== con.from.root
            ) {
              throw new Error("ledger earlier_head disagrees with consistency proof origin");
            }
          }
          hasVerifiedConsistency = true;
          consistencyLabel = "; consistency proof verified";
        } else if (hasEarlierHead) {
          const earlier = doc.earlier_head;
          if (!merciHasExactKeys(earlier, MERCI_HEAD_KEYS) || !merciIsHex64(earlier.root)) {
            throw new Error("invalid ledger earlier_head metadata");
          }
          const earlierSize = merciToNonNegBigInt(earlier.size);
          if (earlierSize === null) throw new Error("invalid ledger earlier_head size");
          const isEmptyGenesis = earlierSize === 0n && earlier.root === MERCI_EMPTY_MERKLE_ROOT;
          const isSameHead = earlierSize === BigInt(doc.head.size) && earlier.root === doc.head.root;
          if (!isEmptyGenesis && !isSameHead) {
            throw new Error(
              "ledger.json omits required RFC 9162 consistency proof for non-trivial earlier_head"
            );
          }
          hasVerifiedConsistency = true;
          consistencyLabel = isEmptyGenesis
            ? "; verified against empty genesis"
            : "; verified against equal checkpoint head";
        }
        if (!Array.isArray(doc.entries) || doc.entries.length !== expectedSize) {
          throw new Error(`entry count ${Array.isArray(doc.entries) ? doc.entries.length : "invalid"} disagrees with tree size ${expectedSize}`);
        }

        let embeddedPolicy = null;
        const hasPolicyField = Object.prototype.hasOwnProperty.call(doc, "policy");
        const hasPolicySummary = Object.prototype.hasOwnProperty.call(doc, "policy_summary");
        if (hasPolicyField) {
          embeddedPolicy = merciValidatePolicy(doc.policy);
          if (!embeddedPolicy) throw new Error("embedded ledger.json policy is invalid");
        } else if (hasPolicySummary) {
          throw new Error("ledger.json contains policy_summary without policy");
        }
        const basePolicy = runUploadedPolicy ?? embeddedPolicy;
        const tightened = merciTightenPolicy(basePolicy, rawPinTree);
        if (!tightened.ok) throw new Error(tightened.error);
        const activePolicy = tightened.policy;
        const checkPublishedSummary =
          runUploadedPolicy === null && !rawPinTree && embeddedPolicy !== null && hasPolicySummary;

        const verifyPublishedSummary = (admittedIndices, totalEntries) => {
          const sum = doc.policy_summary;
          const sumKeysOk =
            merciIsPlainObject(sum) &&
            Object.keys(sum).every((k) => MERCI_POLICY_SUMMARY_ALLOWED_KEYS.has(k));
          const latestExpected = admittedIndices.length > 0 ? admittedIndices[admittedIndices.length - 1] : undefined;
          const indicesMatch =
            sumKeysOk &&
            Array.isArray(sum.admitted_indices) &&
            sum.admitted_indices.length === admittedIndices.length &&
            sum.admitted_indices.every((v, idx) => v === admittedIndices[idx]) &&
            sum.matched === admittedIndices.length &&
            sum.rejected === totalEntries - admittedIndices.length &&
            (latestExpected === undefined
              ? !Object.prototype.hasOwnProperty.call(sum, "latest_admitted_index")
              : sum.latest_admitted_index === latestExpected);
          if (!indicesMatch) {
            clearBadges();
            if (embeddedPolicy.require_consistency && !hasVerifiedConsistency) {
              throw new Error(
                "published policy requires an RFC 9162 consistency proof, but ledger.json omits one verifiable in browser"
              );
            }
            throw new Error("published policy_summary disagrees with browser-verified policy evaluation");
          }
        };

        let embeddedQuorumPolicy = null;
        const hasQuorumPolicyField = Object.prototype.hasOwnProperty.call(doc, "quorum_policy");
        const hasQuorumSummary = Object.prototype.hasOwnProperty.call(doc, "quorum_summary");
        if (hasQuorumPolicyField) {
          embeddedQuorumPolicy = merciValidateQuorumPolicy(doc.quorum_policy);
          if (!embeddedQuorumPolicy) throw new Error("embedded ledger.json quorum_policy is invalid");
        } else if (hasQuorumSummary) {
          throw new Error("ledger.json contains quorum_summary without quorum_policy");
        }
        const tightenedQuorum = merciTightenQuorumPolicy(embeddedQuorumPolicy, rawPinTree);
        if (!tightenedQuorum.ok) throw new Error(tightenedQuorum.error);
        const activeQuorumPolicy = tightenedQuorum.policy;

        const verifyPublishedQuorumSummary = async (verifiedEntries, pinnedHeadArg) => {
          if (!embeddedQuorumPolicy) return "";
          if (hasQuorumSummary) {
            const qSum = doc.quorum_summary;
            if (
              !merciIsPlainObject(qSum) ||
              !Object.keys(qSum).every((k) => MERCI_QUORUM_SUMMARY_ALLOWED_KEYS.has(k)) ||
              typeof qSum.admitted !== "boolean"
            ) {
              throw new Error("embedded ledger.json quorum_summary is invalid");
            }
            const qEval = merciEvaluateVerifiedEntriesQuorum(
              verifiedEntries,
              embeddedQuorumPolicy,
              hasVerifiedConsistency
            );
            if (!qEval.ok) throw new Error(`quorum evaluation failed: ${qEval.error}`);
            if (qSum.admitted !== qEval.admitted) {
              clearBadges();
              throw new Error(
                "published quorum_summary disagrees with browser-verified quorum evaluation"
              );
            }
            if (!qSum.admitted) {
              if (
                Object.prototype.hasOwnProperty.call(qSum, "bundle_sha256") ||
                Object.prototype.hasOwnProperty.call(qSum, "candidate_tree") ||
                Object.prototype.hasOwnProperty.call(qSum, "witnesses")
              ) {
                throw new Error("blocked quorum_summary must not claim admitted bundle metadata");
              }
            } else {
              if (
                qSum.candidate_tree !== qEval.candidate_tree ||
                !merciIsHex64(qSum.bundle_sha256) ||
                !Array.isArray(qSum.witnesses) ||
                qSum.witnesses.length !== qEval.witnesses.length
              ) {
                clearBadges();
                throw new Error(
                  "published quorum_summary metadata disagrees with browser-verified quorum witnesses"
                );
              }
              for (let i = 0; i < qSum.witnesses.length; i++) {
                const sw = qSum.witnesses[i];
                const ew = qEval.witnesses[i];
                if (
                  !merciHasExactKeys(sw, MERCI_QUORUM_SUMMARY_WITNESS_KEYS) ||
                  sw.obligation_id !== ew.obligation_id ||
                  sw.index !== ew.index ||
                  sw.run_id !== ew.run_id
                ) {
                  clearBadges();
                  throw new Error(
                    "published quorum_summary witnesses disagree with browser-verified matching"
                  );
                }
              }
              const qBytes = await merciFetchBoundedBytes(
                "quorum.bundle.json",
                MERCI_MAX_QUORUM_BUNDLE_BYTES,
                signal
              );
              if (seq !== runSeq) return null;
              const qSha = merciBytesToHex(await merciSha256(qBytes));
              if (seq !== runSeq) return null;
              if (qSha !== qSum.bundle_sha256) {
                throw new Error("quorum.bundle.json SHA-256 digest disagrees with ledger.json quorum_summary");
              }
              const qText = new TextDecoder("utf-8", { fatal: true, ignoreBOM: true }).decode(qBytes);
              const qBundle = merciParseJsonNoDupKeys(qText);
              const qPinnedEarlier = hasEarlierHead ? doc.earlier_head : null;
              const qGate = await merciVerifyAndGateQuorumBundle(
                qBundle,
                embeddedQuorumPolicy,
                pinnedHeadArg,
                qPinnedEarlier
              );
              if (seq !== runSeq) return null;
              if (!qGate.ok) throw new Error(`quorum.bundle.json: ${qGate.error}`);
              if (!qGate.admitted || qGate.candidate_tree !== qSum.candidate_tree) {
                throw new Error("quorum.bundle.json failed published quorum policy verification");
              }
              if (qGate.witnesses.length !== qSum.witnesses.length) {
                throw new Error("quorum.bundle.json witness count disagrees with quorum_summary");
              }
              for (let i = 0; i < qGate.witnesses.length; i++) {
                const gw = qGate.witnesses[i];
                const sw = qSum.witnesses[i];
                if (
                  gw.obligation_id !== sw.obligation_id ||
                  gw.index !== sw.index ||
                  gw.run_id !== sw.run_id ||
                  gw.result !== sw.result ||
                  gw.leaf_hash !== sw.leaf_hash ||
                  gw.candidate_tree !== sw.candidate_tree ||
                  gw.base_head !== sw.base_head ||
                  gw.manifest_sha256 !== sw.manifest_sha256
                ) {
                  throw new Error("quorum.bundle.json witness fields disagree with quorum_summary");
                }
              }
            }
          }
          // Evaluate the active quorum decision (applying any user Pin tree)
          // so Commitment and Quorum verifiers always agree on pinned trees.
          const activeEval = merciEvaluateVerifiedEntriesQuorum(
            verifiedEntries,
            activeQuorumPolicy,
            hasVerifiedConsistency
          );
          if (!activeEval.ok) throw new Error(`quorum evaluation failed: ${activeEval.error}`);
          const label = rawPinTree ? "quorum for pinned tree" : "published quorum";
          if (!activeEval.admitted) return `; ${label} BLOCKED`;
          return `; ${label} admitted (${activeEval.witnesses.length} witnesses, tree ${activeEval.candidate_tree.slice(0, 12)}..)`;
        };

        if (expectedSize === 0) {
          if (expectedRoot !== MERCI_EMPTY_MERKLE_ROOT) {
            throw new Error("empty ledger root does not equal SHA-256(\"\")");
          }
          if (checkPublishedSummary) verifyPublishedSummary([], 0);
          const quorumNote = await verifyPublishedQuorumSummary([], { size: 0, root: expectedRoot });
          if (quorumNote === null || seq !== runSeq) return;
          if (activePolicy) {
            say(`Verified empty ledger root (0 receipts); policy BLOCKED (0/0 admitted)${quorumNote}.`, true);
          } else if (quorumNote) {
            say(`Verified empty ledger root (0 receipts)${quorumNote}.`, quorumNote.includes("BLOCKED"));
          } else {
            say("Verified empty ledger root (0 receipts).");
          }
          return;
        }

        let verified = 0;
        const admittedIndices = [];
        const verifiedEntries = [];
        const pinnedHead = { size: expectedSize, root: expectedRoot };
        for (let i = 0; i < doc.entries.length; i++) {
          const entry = doc.entries[i];
          if (!merciIsPlainObject(entry) || entry.index !== i) {
            throw new Error(`entry #${i} has unexpected index ${String(entry && entry.index)}`);
          }
          const hasCommitted = Object.prototype.hasOwnProperty.call(entry, "committed_receipt");
          const receipt = hasCommitted
            ? entry.committed_receipt
            : {
                schema: MERCI_RECEIPT_SCHEMA,
                run_id: entry.run_id,
                base_head: entry.base_head,
                candidate_tree: entry.candidate_tree,
                producer_sha256: entry.producer_sha256,
                host_os: entry.host_os,
                host_arch: entry.host_arch,
                manifest_sha256: entry.manifest_sha256,
                capture_manifest_sha256: entry.capture_manifest_sha256,
                skip_lean: entry.skip_lean,
                skip_cache_get: entry.skip_cache_get,
                result: entry.result,
                steps: entry.steps,
              };
          const bundle = {
            schema: MERCI_AUDIT_BUNDLE_SCHEMA,
            receipt,
            inclusion: {
              schema: MERCI_INCLUSION_SCHEMA,
              index: entry.index,
              leaf_hash: entry.leaf_hash,
              head: doc.head,
              proof: entry.inclusion_proof,
            },
          };
          const res = await merciVerifyAuditBundle(bundle, pinnedHead, null);
          if (seq !== runSeq) return;
          const matchesSummary =
            res.ok && (!hasCommitted || merciEntryMatchesCommittedReceipt(entry, receipt));
          if (!res.ok) {
            setBadge(entry.index, "failed");
            throw new Error(`receipt #${entry.index}: ${res.error}`);
          }
          if (!matchesSummary) {
            setBadge(entry.index, "failed");
            throw new Error(`receipt #${entry.index}: displayed entry fields disagree with committed receipt`);
          }
          verified += 1;
          verifiedEntries.push({ index: entry.index, run_id: res.run_id, receipt });
          if (activePolicy) {
            const polEval = merciEvaluatePolicy(activePolicy, receipt, hasVerifiedConsistency);
            if (!polEval.ok) {
              setBadge(entry.index, "failed");
              throw new Error(`receipt #${entry.index}: ${polEval.error}`);
            }
            if (polEval.admitted) {
              admittedIndices.push(entry.index);
              setBadge(entry.index, "admitted");
            } else {
              setBadge(entry.index, "blocked");
            }
          } else {
            setBadge(entry.index, "ok");
          }
        }
        if (seq !== runSeq) return;
        if (checkPublishedSummary) verifyPublishedSummary(admittedIndices, doc.entries.length);
        const quorumNote = await verifyPublishedQuorumSummary(verifiedEntries, pinnedHead);
        if (quorumNote === null || seq !== runSeq) return;
        const quorumBlocked = quorumNote.includes("BLOCKED");
        const pinLabel = rawPin ? "pinned root" : "published root";
        if (activePolicy) {
          const policyOrigin = runUploadedPolicy
            ? `local policy ${runUploadedPolicyName || "file"}`
            : embeddedPolicy
              ? "published policy"
              : "pinned tree";
          if (admittedIndices.length > 0) {
            const latest = admittedIndices[admittedIndices.length - 1];
            say(
              `Verified ${verified}/${doc.entries.length} receipts against ${pinLabel} ${expectedRoot.slice(0, 12)}..${consistencyLabel}; ${policyOrigin} admitted ${admittedIndices.length}/${doc.entries.length} (latest #${latest})${quorumNote}.`,
              quorumBlocked
            );
          } else {
            say(
              `Verified ${verified}/${doc.entries.length} receipts against ${pinLabel} ${expectedRoot.slice(0, 12)}..${consistencyLabel}; ${policyOrigin} BLOCKED (0/${doc.entries.length} admitted)${quorumNote}.`,
              true
            );
          }
        } else {
          say(
            `Verified ${verified}/${doc.entries.length} receipts against ${pinLabel} ${expectedRoot.slice(0, 12)}..${consistencyLabel}${quorumNote}.`,
            quorumBlocked
          );
        }
      } catch (err) {
        if (seq !== runSeq) return;
        say(`Verification failed: ${err.message}`, true);
      } finally {
        if (activeAbort === controller) activeAbort = null;
        if (seq === runSeq && policyLoadState !== "loading") button.disabled = false;
      }
    };

    button.addEventListener("click", run);
    for (const input of [pinInput, pinTreeInput]) {
      if (!input) continue;
      input.addEventListener("input", () => {
        resetInteractive();
        if (policyLoadState === "idle") say("");
      });
      input.addEventListener("keydown", (event) => {
        if (event.key === "Enter") {
          event.preventDefault();
          run();
        }
      });
    }
    if (policyFileInput) {
      policyFileInput.addEventListener("change", async () => {
        const loadSeq = ++policyLoadSeq;
        runSeq += 1;
        abortInFlight();
        clearBadges();
        // Invalidate any previously uploaded policy immediately so a failed,
        // oversized, or pending replacement can never fall back to an older policy.
        uploadedPolicy = null;
        uploadedPolicyName = "";
        const file = policyFileInput.files && policyFileInput.files[0];
        if (!file) {
          policyLoadState = "idle";
          if (policyClearBtn) policyClearBtn.hidden = true;
          button.disabled = false;
          say("");
          return;
        }
        if (typeof file.size === "number" && file.size > MERCI_MAX_POLICY_BYTES) {
          policyLoadState = "error";
          if (policyClearBtn) policyClearBtn.hidden = false;
          policyFileInput.value = "";
          button.disabled = false;
          say(`Local policy file exceeds ${MERCI_MAX_POLICY_BYTES} byte limit.`, true);
          return;
        }
        policyLoadState = "loading";
        if (policyClearBtn) policyClearBtn.hidden = false;
        button.disabled = true;
        say("Loading local policy file...");
        try {
          const bytes = new Uint8Array(await file.arrayBuffer());
          if (loadSeq !== policyLoadSeq) return;
          if (bytes.byteLength > MERCI_MAX_POLICY_BYTES) {
            throw new Error(`exceeds ${MERCI_MAX_POLICY_BYTES} byte limit`);
          }
          const text = new TextDecoder("utf-8", { fatal: true, ignoreBOM: true }).decode(bytes);
          const parsed = merciParseJsonNoDupKeys(text);
          const validated = merciValidatePolicy(parsed);
          if (!validated) throw new Error("invalid merci.ledger.policy.v1 JSON document");
          uploadedPolicy = validated;
          uploadedPolicyName = typeof file.name === "string" ? file.name : "policy.json";
          policyLoadState = "idle";
          if (policyClearBtn) policyClearBtn.hidden = false;
          button.disabled = false;
          say(`Loaded local policy ${uploadedPolicyName}; click Verify proofs (SHA-256) to evaluate.`);
        } catch (err) {
          if (loadSeq !== policyLoadSeq) return;
          uploadedPolicy = null;
          uploadedPolicyName = "";
          policyLoadState = "error";
          if (policyClearBtn) policyClearBtn.hidden = false;
          policyFileInput.value = "";
          button.disabled = false;
          say(`Could not load local policy: ${err.message}`, true);
        }
      });
    }
    if (policyClearBtn) {
      policyClearBtn.addEventListener("click", () => {
        policyLoadSeq += 1;
        policyLoadState = "idle";
        uploadedPolicy = null;
        uploadedPolicyName = "";
        resetInteractive();
        policyClearBtn.hidden = true;
        if (policyFileInput) policyFileInput.value = "";
        say("Cleared local policy.");
      });
    }
  }

  function quorumVerify(main) {
    const bar = main.querySelector("[data-quorum-verify]");
    if (!bar) return;
    bar.hidden = false;
    const button = bar.querySelector("[data-quorum-run]");
    const bundleFileInput = bar.querySelector("[data-quorum-bundle-file]");
    const policyFileInput = bar.querySelector("[data-quorum-policy-file]");
    const clearBtn = bar.querySelector("[data-quorum-clear]");
    const statusEl = bar.querySelector("[data-quorum-status]");
    const pinInput = main.querySelector("[data-ledger-pin]");
    const pinTreeInput = main.querySelector("[data-ledger-pin-tree]");
    const hasWebCrypto = Boolean(globalThis.crypto && globalThis.crypto.subtle);

    let qRunSeq = 0;
    let qActiveAbort = null;
    let qBundleLoadSeq = 0;
    let qPolicyLoadSeq = 0;
    let qBundleLoadState = "idle";
    let qPolicyLoadState = "idle";
    let uploadedBundle = null;
    let uploadedBundleName = "";
    let uploadedPolicy = null;
    let uploadedPolicyName = "";

    const abortQuorumInFlight = () => {
      if (qActiveAbort) {
        qActiveAbort.abort();
        qActiveAbort = null;
      }
    };

    const say = (text, isError = false) => {
      statusEl.textContent = text;
      statusEl.className = isError ? "note worse" : "note";
    };
    const updateButtons = () => {
      const busy = qBundleLoadState === "loading" || qPolicyLoadState === "loading";
      button.disabled = busy;
      if (clearBtn) {
        clearBtn.hidden =
          !uploadedBundle &&
          !uploadedPolicy &&
          qBundleLoadState === "idle" &&
          qPolicyLoadState === "idle";
      }
    };

    const run = async () => {
      if (qBundleLoadState === "loading" || qPolicyLoadState === "loading") {
        say("Local quorum file is still loading; wait or click Clear quorum uploads.", true);
        return;
      }
      if (qBundleLoadState === "error" || qPolicyLoadState === "error") {
        say("Selected local quorum file failed to load; choose a valid file or click Clear quorum uploads.", true);
        return;
      }
      const seq = ++qRunSeq;
      abortQuorumInFlight();
      const controller = typeof AbortController === "function" ? new AbortController() : null;
      qActiveAbort = controller;
      const signal = controller ? controller.signal : null;
      if (!hasWebCrypto) {
        say("Browser SHA-256 verification requires a secure context (https or localhost).", true);
        return;
      }
      const rawPin = pinInput ? pinInput.value.trim().toLowerCase() : "";
      if (rawPin && !merciIsHex64(rawPin)) {
        say("Pinned root must be 64 lowercase hex digits.", true);
        return;
      }
      const rawPinTree = pinTreeInput ? pinTreeInput.value.trim().toLowerCase() : "";
      if (rawPinTree && !merciIsGitOid(rawPinTree)) {
        say("Pinned candidate tree must be 40 or 64 lowercase hex digits.", true);
        return;
      }

      const runBundle = uploadedBundle;
      const runBundleName = uploadedBundleName;
      const runPolicy = uploadedPolicy;
      const runPolicyName = uploadedPolicyName;

      button.disabled = true;
      say("Verifying multi-receipt quorum bundle (SHA-256)...");
      try {
        let targetBundle = runBundle;
        let bundleOrigin = runBundle ? `local bundle ${runBundleName || "file"}` : "published quorum.bundle.json";
        if (!targetBundle) {
          const expectedBundleSha = main.dataset.quorumBundleSha256 ?? "";
          if (!merciIsHex64(expectedBundleSha)) {
            say("No published quorum.bundle.json (quorum blocked at publish time); upload a local quorum bundle JSON to verify.", true);
            return;
          }
          const rawBytes = await merciFetchBoundedBytes(
            "quorum.bundle.json",
            MERCI_MAX_QUORUM_BUNDLE_BYTES,
            signal
          );
          if (seq !== qRunSeq) return;
          const actualSha = merciBytesToHex(await merciSha256(rawBytes));
          if (seq !== qRunSeq) return;
          if (actualSha !== expectedBundleSha) {
            throw new Error("quorum.bundle.json SHA-256 digest does not match index.html commitment");
          }
          const text = new TextDecoder("utf-8", { fatal: true, ignoreBOM: true }).decode(rawBytes);
          targetBundle = merciParseJsonNoDupKeys(text);
        }

        let basePolicy = runPolicy;
        let policyOrigin = runPolicy ? `local policy ${runPolicyName || "file"}` : "published quorum-policy.json";
        if (!basePolicy) {
          const expectedPolicySha = main.dataset.quorumPolicySha256 ?? "";
          if (merciIsHex64(expectedPolicySha)) {
            const rawBytes = await merciFetchBoundedBytes(
              "quorum-policy.json",
              MERCI_MAX_QUORUM_POLICY_BYTES,
              signal
            );
            if (seq !== qRunSeq) return;
            const actualSha = merciBytesToHex(await merciSha256(rawBytes));
            if (seq !== qRunSeq) return;
            if (actualSha !== expectedPolicySha) {
              throw new Error("quorum-policy.json SHA-256 digest does not match index.html commitment");
            }
            const text = new TextDecoder("utf-8", { fatal: true, ignoreBOM: true }).decode(rawBytes);
            basePolicy = merciValidateQuorumPolicy(merciParseJsonNoDupKeys(text));
            if (!basePolicy) throw new Error("published quorum-policy.json is invalid");
          }
        }
        const tightened = merciTightenQuorumPolicy(basePolicy, rawPinTree);
        if (!tightened.ok) throw new Error(tightened.error);
        const activePolicy = tightened.policy;

        let expectedHead = null;
        let expectedEarlier = null;
        let trustLabel = "unpinned bundle head";
        if (!runBundle) {
          const expectedRoot = rawPin || (main.dataset.ledgerRoot ?? "");
          const expectedSizeRaw = main.dataset.ledgerSize ?? "";
          const expectedSize = /^\d+$/.test(expectedSizeRaw) ? Number(expectedSizeRaw) : NaN;
          if (!Number.isSafeInteger(expectedSize) || !merciIsHex64(expectedRoot)) {
            throw new Error("invalid ledger head metadata");
          }
          expectedHead = { size: expectedSize, root: expectedRoot };
          trustLabel = rawPin ? "pinned root" : "published root";
          const earlierSizeRaw = main.dataset.ledgerEarlierSize ?? "";
          const earlierRoot = main.dataset.ledgerEarlierRoot ?? "";
          if (earlierSizeRaw !== "" || earlierRoot !== "") {
            const earlierSize = /^\d+$/.test(earlierSizeRaw) ? Number(earlierSizeRaw) : NaN;
            if (!Number.isSafeInteger(earlierSize) || !merciIsHex64(earlierRoot)) {
              throw new Error("invalid earlier checkpoint metadata");
            }
            expectedEarlier = { size: earlierSize, root: earlierRoot };
          }
        } else if (rawPin) {
          const bSize =
            targetBundle && merciIsPlainObject(targetBundle.head) ? targetBundle.head.size : null;
          if (merciToNonNegBigInt(bSize) === null) {
            throw new Error("uploaded quorum bundle has invalid head size");
          }
          expectedHead = { size: bSize, root: rawPin };
          trustLabel = "pinned root";
        }

        const res = activePolicy
          ? await merciVerifyAndGateQuorumBundle(targetBundle, activePolicy, expectedHead, expectedEarlier)
          : await merciVerifyQuorumBundle(targetBundle, expectedHead, expectedEarlier);
        if (seq !== qRunSeq) return;
        if (!res.ok) throw new Error(res.error);
        if (!activePolicy && rawPinTree && res.candidate_tree !== rawPinTree) {
          throw new Error("quorum bundle candidate_tree does not match pinned candidate tree");
        }
        const conLabel = res.consistency_verified ? ", consistent" : "";
        if (activePolicy) {
          if (res.admitted) {
            say(
              `Verified ${bundleOrigin} (${trustLabel}${conLabel}, ${res.witnesses.length} witnesses, tree ${res.candidate_tree.slice(0, 12)}..); ${policyOrigin} ADMITTED.`
            );
          } else {
            const kinds = res.violations.slice(0, 3).map((v) => v.kind).join(", ");
            const extra = res.violations.length > 3 ? ` (+${res.violations.length - 3} more)` : "";
            say(
              `Verified ${bundleOrigin} (${trustLabel}${conLabel}); ${policyOrigin} REJECTED (${res.violations.length} violation(s): ${kinds}${extra}).`,
              true
            );
          }
        } else {
          say(
            `Verified ${bundleOrigin} (${trustLabel}${conLabel}, ${res.witnesses.length} witnesses, tree ${res.candidate_tree.slice(0, 12)}..).`
          );
        }
      } catch (err) {
        if (seq !== qRunSeq) return;
        say(`Quorum verification failed: ${err.message}`, true);
      } finally {
        if (qActiveAbort === controller) qActiveAbort = null;
        if (seq === qRunSeq) updateButtons();
      }
    };

    button.addEventListener("click", run);
    for (const input of [pinInput, pinTreeInput]) {
      if (!input) continue;
      input.addEventListener("input", () => {
        qRunSeq += 1;
        abortQuorumInFlight();
        updateButtons();
        if (qBundleLoadState === "idle" && qPolicyLoadState === "idle") say("");
      });
    }
    if (bundleFileInput) {
      bundleFileInput.addEventListener("change", async () => {
        const loadSeq = ++qBundleLoadSeq;
        qRunSeq += 1;
        abortQuorumInFlight();
        uploadedBundle = null;
        uploadedBundleName = "";
        const file = bundleFileInput.files && bundleFileInput.files[0];
        if (!file) {
          qBundleLoadState = "idle";
          updateButtons();
          say("");
          return;
        }
        if (typeof file.size === "number" && file.size > MERCI_MAX_QUORUM_BUNDLE_BYTES) {
          qBundleLoadState = "error";
          bundleFileInput.value = "";
          updateButtons();
          say(`Local quorum bundle exceeds ${MERCI_MAX_QUORUM_BUNDLE_BYTES} byte limit.`, true);
          return;
        }
        qBundleLoadState = "loading";
        updateButtons();
        say("Loading local quorum bundle...");
        try {
          const bytes = new Uint8Array(await file.arrayBuffer());
          if (loadSeq !== qBundleLoadSeq) return;
          if (bytes.byteLength > MERCI_MAX_QUORUM_BUNDLE_BYTES) {
            throw new Error(`exceeds ${MERCI_MAX_QUORUM_BUNDLE_BYTES} byte limit`);
          }
          const text = new TextDecoder("utf-8", { fatal: true, ignoreBOM: true }).decode(bytes);
          const parsed = merciParseJsonNoDupKeys(text);
          if (!merciIsPlainObject(parsed) || parsed.schema !== MERCI_QUORUM_BUNDLE_SCHEMA) {
            throw new Error("invalid merci.ledger.quorum_bundle.v1 JSON document");
          }
          uploadedBundle = parsed;
          uploadedBundleName = typeof file.name === "string" ? file.name : "quorum.bundle.json";
          qBundleLoadState = "idle";
          updateButtons();
          say(`Loaded local quorum bundle ${uploadedBundleName}; click Verify quorum bundle (SHA-256).`);
        } catch (err) {
          if (loadSeq !== qBundleLoadSeq) return;
          uploadedBundle = null;
          uploadedBundleName = "";
          qBundleLoadState = "error";
          bundleFileInput.value = "";
          updateButtons();
          say(`Could not load local quorum bundle: ${err.message}`, true);
        }
      });
    }
    if (policyFileInput) {
      policyFileInput.addEventListener("change", async () => {
        const loadSeq = ++qPolicyLoadSeq;
        qRunSeq += 1;
        abortQuorumInFlight();
        uploadedPolicy = null;
        uploadedPolicyName = "";
        const file = policyFileInput.files && policyFileInput.files[0];
        if (!file) {
          qPolicyLoadState = "idle";
          updateButtons();
          say("");
          return;
        }
        if (typeof file.size === "number" && file.size > MERCI_MAX_QUORUM_POLICY_BYTES) {
          qPolicyLoadState = "error";
          policyFileInput.value = "";
          updateButtons();
          say(`Local quorum policy exceeds ${MERCI_MAX_QUORUM_POLICY_BYTES} byte limit.`, true);
          return;
        }
        qPolicyLoadState = "loading";
        updateButtons();
        say("Loading local quorum policy...");
        try {
          const bytes = new Uint8Array(await file.arrayBuffer());
          if (loadSeq !== qPolicyLoadSeq) return;
          if (bytes.byteLength > MERCI_MAX_QUORUM_POLICY_BYTES) {
            throw new Error(`exceeds ${MERCI_MAX_QUORUM_POLICY_BYTES} byte limit`);
          }
          const text = new TextDecoder("utf-8", { fatal: true, ignoreBOM: true }).decode(bytes);
          const parsed = merciParseJsonNoDupKeys(text);
          const validated = merciValidateQuorumPolicy(parsed);
          if (!validated) throw new Error("invalid merci.ledger.quorum_policy.v1 JSON document");
          uploadedPolicy = validated;
          uploadedPolicyName = typeof file.name === "string" ? file.name : "quorum-policy.json";
          qPolicyLoadState = "idle";
          updateButtons();
          say(`Loaded local quorum policy ${uploadedPolicyName}; click Verify quorum bundle (SHA-256).`);
        } catch (err) {
          if (loadSeq !== qPolicyLoadSeq) return;
          uploadedPolicy = null;
          uploadedPolicyName = "";
          qPolicyLoadState = "error";
          policyFileInput.value = "";
          updateButtons();
          say(`Could not load local quorum policy: ${err.message}`, true);
        }
      });
    }
    if (clearBtn) {
      clearBtn.addEventListener("click", () => {
        qBundleLoadSeq += 1;
        qPolicyLoadSeq += 1;
        qRunSeq += 1;
        abortQuorumInFlight();
        qBundleLoadState = "idle";
        qPolicyLoadState = "idle";
        uploadedBundle = null;
        uploadedBundleName = "";
        uploadedPolicy = null;
        uploadedPolicyName = "";
        if (bundleFileInput) bundleFileInput.value = "";
        if (policyFileInput) policyFileInput.value = "";
        updateButtons();
        say("Cleared local quorum uploads.");
      });
    }
  }

  function gossipVerify(main) {
    const bar = main.querySelector("[data-gossip-verify]");
    if (!bar) return;
    bar.hidden = false;
    const button = bar.querySelector("[data-gossip-run]");
    const cpFileInput = bar.querySelector("[data-gossip-checkpoints-file]");
    const proofFileInput = bar.querySelector("[data-gossip-proofs-file]");
    const clearBtn = bar.querySelector("[data-gossip-clear]");
    const statusEl = bar.querySelector("[data-gossip-status]");
    const detailsEl = bar.querySelector("[data-gossip-details]");
    const pinInput = main.querySelector("[data-ledger-pin]");
    const hasWebCrypto = Boolean(globalThis.crypto && globalThis.crypto.subtle);

    let gRunSeq = 0;
    let gActiveAbort = null;
    let gCpLoadSeq = 0;
    let gProofLoadSeq = 0;
    let gCpLoadState = "idle";
    let gProofLoadState = "idle";
    let uploadedCheckpoints = [];
    let uploadedProofs = [];

    const abortGossipInFlight = () => {
      if (gActiveAbort) {
        gActiveAbort.abort();
        gActiveAbort = null;
      }
    };
    const say = (text, isError = false) => {
      statusEl.textContent = text;
      statusEl.className = isError ? "note worse" : "note";
    };
    const showDetails = (lines = [], isError = false) => {
      if (!detailsEl) return;
      detailsEl.className = isError ? "gossip-details worse" : "gossip-details";
      if (typeof detailsEl.replaceChildren === "function") {
        if (typeof document.createElement === "function") {
          detailsEl.replaceChildren(
            ...lines.map((line) => el("span", { class: "line" }, line))
          );
        } else {
          detailsEl.replaceChildren(...lines);
        }
      } else {
        detailsEl.textContent = lines.join("\n");
      }
    };
    const updateButtons = () => {
      const busy = gCpLoadState === "loading" || gProofLoadState === "loading";
      button.disabled = busy;
      if (clearBtn) {
        clearBtn.hidden =
          uploadedCheckpoints.length === 0 &&
          uploadedProofs.length === 0 &&
          gCpLoadState === "idle" &&
          gProofLoadState === "idle";
      }
    };
    const sanitizeLabel = (raw, fallback) => {
      const cleaned = typeof raw === "string" ? raw.replace(/[\p{Cc}]/gu, "").trim() : "";
      return cleaned.length > 0 ? cleaned.slice(0, 128) : fallback;
    };

    const run = async () => {
      if (gCpLoadState === "loading" || gProofLoadState === "loading") {
        showDetails();
        say("Local gossip file is still loading; wait or click Clear gossip uploads.", true);
        return;
      }
      if (gCpLoadState === "error" || gProofLoadState === "error") {
        showDetails();
        say("Selected local gossip file failed to load; choose valid files or click Clear gossip uploads.", true);
        return;
      }
      const seq = ++gRunSeq;
      abortGossipInFlight();
      const controller = typeof AbortController === "function" ? new AbortController() : null;
      gActiveAbort = controller;
      const signal = controller ? controller.signal : null;
      showDetails();
      if (!hasWebCrypto) {
        say("Browser SHA-256 verification requires a secure context (https or localhost).", true);
        return;
      }
      const rawPin = pinInput ? pinInput.value.trim().toLowerCase() : "";
      if (rawPin && !merciIsHex64(rawPin)) {
        say("Pinned root must be 64 lowercase hex digits.", true);
        return;
      }
      const expectedCpSha = main.dataset.checkpointSha256 ?? "";
      if (!merciIsHex64(expectedCpSha)) {
        say("Gossip audit failed: missing or invalid checkpoint.json SHA-256 commitment in page metadata.", true);
        return;
      }
      const expectedSizeRaw = main.dataset.ledgerSize ?? "";
      const expectedSize = /^\d+$/.test(expectedSizeRaw) ? Number(expectedSizeRaw) : NaN;
      const expectedRoot = main.dataset.ledgerRoot ?? "";
      if (!Number.isSafeInteger(expectedSize) || !merciIsHex64(expectedRoot)) {
        say("Gossip audit failed: invalid ledger head metadata.", true);
        return;
      }

      const runCheckpoints = uploadedCheckpoints.slice();
      const runProofs = uploadedProofs.slice();
      button.disabled = true;
      say("Fetching checkpoint.json and auditing gossip (SHA-256)...");
      try {
        const cpBytes = await merciFetchBoundedBytes(
          "checkpoint.json",
          MERCI_MAX_CHECKPOINT_BYTES,
          signal
        );
        if (seq !== gRunSeq) return;
        const cpSha = merciBytesToHex(await merciSha256(cpBytes));
        if (seq !== gRunSeq) return;
        if (cpSha !== expectedCpSha) {
          throw new Error("checkpoint.json SHA-256 digest does not match index.html commitment");
        }
        const cpText = new TextDecoder("utf-8", { fatal: true, ignoreBOM: true }).decode(cpBytes);
        const siteHead = merciParseCheckpoint(
          merciParseJsonNoDupKeys(cpText, MERCI_MAX_CHECKPOINT_JSON_NODES)
        );
        if (!siteHead) throw new Error("published checkpoint.json is invalid");
        if (siteHead.size !== expectedSize || siteHead.root !== expectedRoot) {
          throw new Error("published checkpoint.json disagrees with index.html ledger head metadata");
        }

        const observations = [{ label: "published checkpoint.json", head: siteHead }];
        const proofs = [];

        let earlierHead = null;
        const earlierSizeRaw = main.dataset.ledgerEarlierSize ?? "";
        const earlierRoot = main.dataset.ledgerEarlierRoot ?? "";
        if (earlierSizeRaw !== "" || earlierRoot !== "") {
          const earlierSize = /^\d+$/.test(earlierSizeRaw) ? Number(earlierSizeRaw) : NaN;
          const parsedEarlier = merciParseHead({ size: earlierSize, root: earlierRoot });
          if (!parsedEarlier) throw new Error("invalid earlier checkpoint metadata");
          earlierHead = { size: parsedEarlier.size, root: parsedEarlier.root };
          observations.push({ label: "published earlier checkpoint", head: earlierHead });
        }

        // A root-only `Pin root` does not carry a tree size, so it must never
        // be fabricated into a same-size gossip checkpoint observation. Record
        // any published-head mismatch separately while still auditing every
        // explicitly sized checkpoint and proof so genuine equivocation is
        // never masked by a populated pin field.
        const pinMismatch = Boolean(rawPin && rawPin !== siteHead.root);
        const pinMatchesEarlier = Boolean(pinMismatch && earlierHead && rawPin === earlierHead.root);
        const pinMismatchNote = pinMismatch
          ? pinMatchesEarlier
            ? `Pinned root mismatch: Pin root matches earlier checkpoint (size ${earlierHead.size}), not published head (size ${siteHead.size}); root-only Pin root does not indicate equivocation`
            : `Pinned root mismatch: published checkpoint.json (size ${siteHead.size}) has root ${siteHead.root.slice(0, 12)}.., not ${rawPin.slice(0, 12)}..`
          : "";
        const pinDetailLines = pinMismatch
          ? [
              `pinned root (size unknown): ${rawPin}`,
              ...(pinMatchesEarlier
                ? [`published earlier checkpoint (size ${earlierHead.size}): ${earlierHead.root}`]
                : []),
              `published checkpoint.json (size ${siteHead.size}): ${siteHead.root}`,
            ]
          : [];

        const expectedConSha = main.dataset.consistencyProofSha256 ?? "";
        if (expectedConSha !== "") {
          if (!merciIsHex64(expectedConSha)) {
            throw new Error("invalid consistency.proof.json SHA-256 commitment in page metadata");
          }
          const conBytes = await merciFetchBoundedBytes(
            "consistency.proof.json",
            MERCI_MAX_PROOF_BUNDLE_BYTES,
            signal
          );
          if (seq !== gRunSeq) return;
          const conSha = merciBytesToHex(await merciSha256(conBytes));
          if (seq !== gRunSeq) return;
          if (conSha !== expectedConSha) {
            throw new Error("consistency.proof.json SHA-256 digest does not match index.html commitment");
          }
          const conText = new TextDecoder("utf-8", { fatal: true, ignoreBOM: true }).decode(conBytes);
          const conBundle = merciParseJsonNoDupKeys(conText, MERCI_MAX_PROOF_JSON_NODES);
          const verifiedPublished = await merciVerifyConsistencyBundle(
            conBundle,
            earlierHead,
            siteHead
          );
          if (seq !== gRunSeq) return;
          if (!verifiedPublished.ok) {
            throw new Error(`published consistency.proof.json: ${verifiedPublished.error}`);
          }
          proofs.push(conBundle);
        }

        const reservedLabels = new Set(observations.map((o) => o.label));
        const labelCounts = new Map();
        for (let i = 0; i < runCheckpoints.length; i++) {
          const item = runCheckpoints[i];
          const base = item.label;
          let label = base;
          if (reservedLabels.has(label) || labelCounts.has(label)) {
            let n = (labelCounts.get(base) ?? 1) + 1;
            while (reservedLabels.has(`${base} (#${n})`)) n += 1;
            labelCounts.set(base, n);
            label = `${base} (#${n})`;
          } else {
            labelCounts.set(base, 1);
          }
          reservedLabels.add(label);
          observations.push({ label, head: item.head });
        }
        for (const p of runProofs) proofs.push(p);

        if (observations.length > MERCI_MAX_GOSSIP_CHECKPOINTS) {
          throw new Error(
            `combined checkpoint count (${observations.length}) exceeds ${MERCI_MAX_GOSSIP_CHECKPOINTS} limit`
          );
        }
        if (proofs.length > MERCI_MAX_GOSSIP_PROOFS) {
          throw new Error(
            `combined consistency proof count (${proofs.length}) exceeds ${MERCI_MAX_GOSSIP_PROOFS} limit`
          );
        }

        const report = await merciAuditGossip(observations, proofs, signal);
        if (seq !== gRunSeq) return;
        if (!report.ok) throw new Error(report.error);

        const cpSummary = `${plural(report.checkpoints_checked, "checkpoint", "checkpoints")}, ${plural(report.proofs_verified, "proof", "proofs")} verified`;
        const pinSuffix = pinMismatch ? `; ${pinMismatchNote}` : "";
        if (report.verdict === "consistent") {
          const sizes = report.timeline.map((h) => String(h.size)).join(" -> ");
          const timelineLines = report.timeline.map((h) => `size ${h.size}: ${h.root}`);
          if (pinMismatch) {
            const hint = pinMatchesEarlier
              ? ""
              : " (upload a full checkpoint.json with tree size to test for equivocation)";
            say(
              `${pinMismatchNote}${hint}; explicitly sized checkpoints are CONSISTENT (${cpSummary}; linear timeline size ${sizes}).`,
              true
            );
            showDetails([...pinDetailLines, ...timelineLines], true);
          } else {
            say(`Gossip CONSISTENT: ${cpSummary}; linear timeline (size ${sizes}).`);
            showDetails(timelineLines, false);
          }
        } else if (report.verdict === "incomplete") {
          const gapText = report.gaps
            .slice(0, 4)
            .map((g) => `${g.from.size}->${g.to.size}`)
            .join(", ");
          const extra = report.gaps.length > 4 ? ` (+${report.gaps.length - 4} more)` : "";
          say(
            `Gossip INCOMPLETE: ${cpSummary}; ${plural(report.gaps.length, "unlinked gap", "unlinked gaps")} (${gapText}${extra})${pinSuffix}.`,
            true
          );
          showDetails(
            [
              ...pinDetailLines,
              ...report.gaps.map(
                (g) =>
                  `gap: size ${g.from.size} (${g.from.root.slice(0, 12)}..) -> size ${g.to.size} (${g.to.root.slice(0, 12)}..)`
              ),
            ],
            true
          );
        } else if (report.verdict === "equivocation") {
          const first = report.conflicts.find((c) => c.between_observations) ?? report.conflicts[0];
          const obsRoots = new Set(
            first.witnesses.filter((w) => w.kind === "observation").map((w) => w.root)
          );
          const proofOnlyCount = first.roots.filter((r) => !obsRoots.has(r)).length;
          const proofExtra =
            proofOnlyCount > 0
              ? ` plus ${plural(proofOnlyCount, "proof-only root", "proof-only roots")}`
              : "";
          say(
            `EQUIVOCATION DETECTED at size ${first.size}: ${obsRoots.size} distinct roots across independent checkpoints${proofExtra} (${cpSummary})${pinSuffix}.`,
            true
          );
          const lines = [...pinDetailLines];
          for (const c of report.conflicts) {
            const kindTag = c.between_observations ? "equivocation" : "proof_conflict";
            lines.push(`conflict at size ${c.size} (${kindTag}, ${c.roots.length} roots):`);
            for (const w of c.witnesses) {
              lines.push(`  [${w.kind}] ${w.label}: ${w.root}`);
            }
          }
          showDetails(lines, true);
        } else {
          const first = report.conflicts[0];
          const hasObsAtSize = first.witnesses.some((w) => w.kind === "observation");
          const conflictDesc = hasObsAtSize
            ? "unpinned proof endpoint disagrees with checkpoint"
            : "unpinned proof endpoints disagree with each other";
          say(
            `PROOF CONFLICT at size ${first.size}: ${conflictDesc} (${first.roots.length} distinct roots; ${cpSummary})${pinSuffix}.`,
            true
          );
          const lines = [...pinDetailLines];
          for (const c of report.conflicts) {
            lines.push(`proof conflict at size ${c.size} (${c.roots.length} roots):`);
            for (const w of c.witnesses) {
              lines.push(`  [${w.kind}] ${w.label}: ${w.root}`);
            }
          }
          showDetails(lines, true);
        }
      } catch (err) {
        if (seq !== gRunSeq) return;
        showDetails();
        say(`Gossip audit failed: ${err.message}`, true);
      } finally {
        if (gActiveAbort === controller) gActiveAbort = null;
        if (seq === gRunSeq) updateButtons();
      }
    };

    button.addEventListener("click", run);
    if (pinInput) {
      pinInput.addEventListener("input", () => {
        gRunSeq += 1;
        abortGossipInFlight();
        showDetails();
        updateButtons();
        if (gCpLoadState === "idle" && gProofLoadState === "idle") say("");
      });
    }
    if (cpFileInput) {
      cpFileInput.addEventListener("change", async () => {
        const loadSeq = ++gCpLoadSeq;
        gRunSeq += 1;
        abortGossipInFlight();
        showDetails();
        uploadedCheckpoints = [];
        const fileList = cpFileInput.files ? [...cpFileInput.files] : [];
        if (fileList.length === 0) {
          gCpLoadState = "idle";
          updateButtons();
          say("");
          return;
        }
        if (fileList.length > MERCI_MAX_GOSSIP_CHECKPOINTS) {
          gCpLoadState = "error";
          cpFileInput.value = "";
          updateButtons();
          say(
            `Too many checkpoint files (${fileList.length}); at most ${MERCI_MAX_GOSSIP_CHECKPOINTS} allowed.`,
            true
          );
          return;
        }
        for (const f of fileList) {
          if (typeof f.size === "number" && f.size > MERCI_MAX_CHECKPOINT_BYTES) {
            gCpLoadState = "error";
            cpFileInput.value = "";
            updateButtons();
            say(
              `Local checkpoint ${sanitizeLabel(f.name, "file")} exceeds ${MERCI_MAX_CHECKPOINT_BYTES} byte limit.`,
              true
            );
            return;
          }
        }
        gCpLoadState = "loading";
        updateButtons();
        say(`Loading ${plural(fileList.length, "checkpoint file", "checkpoint files")}...`);
        try {
          const loaded = [];
          for (let i = 0; i < fileList.length; i++) {
            const f = fileList[i];
            const label = sanitizeLabel(f.name, `checkpoint-${i + 1}`);
            const bytes = new Uint8Array(await f.arrayBuffer());
            if (loadSeq !== gCpLoadSeq) return;
            if (bytes.byteLength > MERCI_MAX_CHECKPOINT_BYTES) {
              throw new Error(`${label} exceeds ${MERCI_MAX_CHECKPOINT_BYTES} byte limit`);
            }
            const text = new TextDecoder("utf-8", { fatal: true, ignoreBOM: true }).decode(bytes);
            const parsed = merciParseCheckpoint(
              merciParseJsonNoDupKeys(text, MERCI_MAX_CHECKPOINT_JSON_NODES)
            );
            if (!parsed) {
              throw new Error(`${label} is not a valid merci.ledger.checkpoint.v1 document`);
            }
            loaded.push({ label, head: parsed });
          }
          if (loadSeq !== gCpLoadSeq) return;
          uploadedCheckpoints = loaded;
          gCpLoadState = "idle";
          updateButtons();
          say(
            `Loaded ${plural(loaded.length, "local checkpoint", "local checkpoints")}; click Audit gossip (SHA-256).`
          );
        } catch (err) {
          if (loadSeq !== gCpLoadSeq) return;
          uploadedCheckpoints = [];
          gCpLoadState = "error";
          cpFileInput.value = "";
          updateButtons();
          say(`Could not load local checkpoints: ${err.message}`, true);
        }
      });
    }
    if (proofFileInput) {
      proofFileInput.addEventListener("change", async () => {
        const loadSeq = ++gProofLoadSeq;
        gRunSeq += 1;
        abortGossipInFlight();
        showDetails();
        uploadedProofs = [];
        const fileList = proofFileInput.files ? [...proofFileInput.files] : [];
        if (fileList.length === 0) {
          gProofLoadState = "idle";
          updateButtons();
          say("");
          return;
        }
        if (fileList.length > MERCI_MAX_GOSSIP_PROOFS) {
          gProofLoadState = "error";
          proofFileInput.value = "";
          updateButtons();
          say(
            `Too many consistency proof files (${fileList.length}); at most ${MERCI_MAX_GOSSIP_PROOFS} allowed.`,
            true
          );
          return;
        }
        for (const f of fileList) {
          if (typeof f.size === "number" && f.size > MERCI_MAX_PROOF_BUNDLE_BYTES) {
            gProofLoadState = "error";
            proofFileInput.value = "";
            updateButtons();
            say(
              `Local proof ${sanitizeLabel(f.name, "file")} exceeds ${MERCI_MAX_PROOF_BUNDLE_BYTES} byte limit.`,
              true
            );
            return;
          }
        }
        gProofLoadState = "loading";
        updateButtons();
        say(`Loading ${plural(fileList.length, "consistency proof", "consistency proofs")}...`);
        try {
          const loaded = [];
          for (let i = 0; i < fileList.length; i++) {
            const f = fileList[i];
            const label = sanitizeLabel(f.name, `proof-${i + 1}`);
            const bytes = new Uint8Array(await f.arrayBuffer());
            if (loadSeq !== gProofLoadSeq) return;
            if (bytes.byteLength > MERCI_MAX_PROOF_BUNDLE_BYTES) {
              throw new Error(`${label} exceeds ${MERCI_MAX_PROOF_BUNDLE_BYTES} byte limit`);
            }
            const text = new TextDecoder("utf-8", { fatal: true, ignoreBOM: true }).decode(bytes);
            const parsed = merciParseJsonNoDupKeys(text, MERCI_MAX_PROOF_JSON_NODES);
            const snap = merciSnapshotConsistencyBundle(parsed);
            if (!snap.ok) {
              throw new Error(`${label}: ${snap.error}`);
            }
            loaded.push({
              schema: MERCI_CONSISTENCY_SCHEMA,
              from: { size: snap.bundle.from.size, root: snap.bundle.from.root },
              to: { size: snap.bundle.to.size, root: snap.bundle.to.root },
              proof: snap.bundle.proof,
            });
          }
          if (loadSeq !== gProofLoadSeq) return;
          uploadedProofs = loaded;
          gProofLoadState = "idle";
          updateButtons();
          say(
            `Loaded ${plural(loaded.length, "local consistency proof", "local consistency proofs")}; click Audit gossip (SHA-256).`
          );
        } catch (err) {
          if (loadSeq !== gProofLoadSeq) return;
          uploadedProofs = [];
          gProofLoadState = "error";
          proofFileInput.value = "";
          updateButtons();
          say(`Could not load local consistency proofs: ${err.message}`, true);
        }
      });
    }
    if (clearBtn) {
      clearBtn.addEventListener("click", () => {
        gCpLoadSeq += 1;
        gProofLoadSeq += 1;
        gRunSeq += 1;
        abortGossipInFlight();
        gCpLoadState = "idle";
        gProofLoadState = "idle";
        uploadedCheckpoints = [];
        uploadedProofs = [];
        if (cpFileInput) cpFileInput.value = "";
        if (proofFileInput) proofFileInput.value = "";
        showDetails();
        updateButtons();
        say("Cleared local gossip uploads.");
      });
    }
  }

  // Last, so every helper above is initialized before runs/ledger use them.
  const main = document.querySelector("main[data-project]");
  if (main) runs(main.dataset.project, main.dataset.statusSha256 ?? "");
  const ledgerMain = document.querySelector("main[data-ledger]");
  if (ledgerMain) {
    ledgerVerify(ledgerMain);
    quorumVerify(ledgerMain);
    gossipVerify(ledgerMain);
  }
})();
