//! The pure parts of `merci.js`, run under Node: case folding that never
//! moves a search offset, snapshots of status documents, the diff between
//! runs, and the tenant store. Without Node on `PATH` each test says so and
//! checks nothing.

use std::io::Write as _;
use std::path::Path;
use std::process::{Command, Stdio};

use wills::{Evaluator, ProjectId, Target, Workspace};

const SCRIPT: &str = include_str!("../src/merci.js");

/// Runs the shipped script, then `probe`, with `input` on standard input.
fn node(probe: &str, input: &str) {
    let child = Command::new("node")
        .arg("-e")
        .arg(format!("{SCRIPT}\n{probe}"))
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn();
    let Ok(mut child) = child else {
        eprintln!("node is not on PATH; merci.js unchecked");
        return;
    };
    child
        .stdin
        .take()
        .expect("piped stdin")
        .write_all(input.as_bytes())
        .expect("node reads its input");
    let output = child.wait_with_output().expect("node runs");
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

/// Every Unicode scalar value keeps its UTF-16 length under the fold, and a
/// match after a length-changing letter lands where it is in the original.
#[test]
fn folding_never_moves_a_search_offset() {
    node(
        r#"
const assert = require("node:assert");
for (let point = 0; point <= 0x10ffff; point++) {
  if (point >= 0xd800 && point <= 0xdfff) continue;
  const char = String.fromCodePoint(point);
  assert.strictEqual(merciFold(char).length, char.length, point.toString(16));
}
assert.strictEqual(merciFold("İx").indexOf("x"), "İx".indexOf("x"));
assert.strictEqual(merciFold("ABC-Model.Only"), "abc-model.only");
"#,
        "",
    );
}

fn marcellus_status() -> String {
    let workspace = Workspace::open(Path::new(env!("CARGO_MANIFEST_DIR")).join(".."))
        .expect("the Merci root opens");
    let loaded = workspace
        .load(&ProjectId::new("marcellus").unwrap())
        .unwrap();
    let evaluator = Evaluator::new(
        &loaded.project,
        &loaded.records,
        &loaded.observed,
        Target::default(),
    );
    merci_ui::render(&[merci_ui::Page {
        evaluator: &evaluator,
        moved: None,
    }])
    .into_iter()
    .find(|(path, _)| path.as_str() == "marcellus/status.json")
    .expect("a status document")
    .1
}

/// A snapshot of the committed Marcellus status, diffs that regress and
/// improve, and a store that isolates tenants, keeps the newest runs, and
/// survives corrupted, full, and blocked storage.
#[test]
fn runs_snapshot_diff_and_store() {
    node(
        r#"
const assert = require("node:assert");
const status = JSON.parse(require("node:fs").readFileSync(0, "utf8"));
const snap = merciSnapshot(status);
assert.strictEqual(snap.project, "marcellus");
assert.strictEqual(snap.claims.length, status.claims.length);
assert.ok(merciValidSnapshot(snap));

// Not status documents.
for (const bad of [null, 7, {}, { ...status, schema: 2 }, { ...status, project: "../x" },
  { ...status, claims: [{ id: "A", status: "great" }] },
  { ...status, evidence: [{ id: "e", verdict: "maybe", freshness: "current" }] },
  { ...status, files: "all" }]) {
  assert.throws(() => merciSnapshot(bad));
}

// The same snapshot changes nothing.
const same = merciDiff(snap, snap);
assert.ok(same.empty && !same.regressed && !same.improved);

// A weaker claim, a check that stops passing, and a new sorry regress.
const worse = structuredClone(snap);
const [claim, was] = worse.claims[0];
worse.claims[0][1] = "unsupported";
const held = worse.evidence.findIndex((row) => merciCheckState(row) === MERCI_HOLDS);
worse.evidence[held] = [worse.evidence[held][0], "fail", "current"];
worse.sorry.push("demo-lean Demo.Proofs:3:2");
worse.revision = "f".repeat(40);
const down = merciDiff(snap, worse);
assert.ok(down.regressed && !down.improved && !down.empty);
assert.deepStrictEqual(down.claims, [{ id: claim, before: was, after: "unsupported" }]);
assert.deepStrictEqual(down.sorry.added, ["demo-lean Demo.Proofs:3:2"]);
assert.deepStrictEqual(down.revision, { before: snap.revision, after: "f".repeat(40) });
const up = merciDiff(worse, snap);
assert.ok(up.improved && !up.regressed);
assert.deepStrictEqual(up.sorry.removed, ["demo-lean Demo.Proofs:3:2"]);

// A claim that disappears is a regression; a new one is not.
const fewer = structuredClone(snap);
fewer.claims.pop();
assert.ok(merciDiff(snap, fewer).regressed);
assert.ok(!merciDiff(fewer, snap).regressed);

// The store.
const memory = () => {
  const map = new Map();
  return { map, getItem: (k) => (map.has(k) ? map.get(k) : null), setItem: (k, v) => { map.set(k, String(v)); } };
};
const run = (n, snapshot = snap) => ({ id: n.toString(16).padStart(64, "0"), seen: n, source: "site", snapshot });
const storage = memory();
const store = merciStore(storage);
assert.deepStrictEqual(store.tenants().map((t) => t.id), ["local"]);
assert.strictEqual(store.current(), "local");
const acme = store.addTenant("Acme CI");
assert.strictEqual(acme, "acme-ci");
assert.strictEqual(store.addTenant("acme ci"), "acme-ci-2");
assert.strictEqual(store.addTenant("   "), null);
assert.ok(store.select(acme) && store.current() === acme);
assert.ok(!store.select("nobody"));

assert.deepStrictEqual(store.add(acme, "marcellus", run(1)), { added: true, stored: true, dropped: 0 });
assert.strictEqual(store.runs("local", "marcellus").length, 0, "tenants are isolated");
assert.strictEqual(store.runs(acme, "marcellus").length, 1);
assert.strictEqual(store.add(acme, "marcellus", run(1)).added, false, "a run is recorded once");
assert.strictEqual(store.add(acme, "other", run(2)).stored, false, "a run belongs to its project");
assert.strictEqual(store.add("../x", "marcellus", run(3)).stored, false);
assert.strictEqual(store.add(acme, "marcellus", { ...run(4), id: "not hex" }).stored, false);

for (let n = 2; n <= MERCI_MAX_RUNS + 5; n++) store.add(acme, "marcellus", run(n));
const kept = store.runs(acme, "marcellus");
assert.strictEqual(kept.length, MERCI_MAX_RUNS);
assert.strictEqual(kept[0].seen, 6, "the oldest runs go first");
assert.ok(store.remove(acme, "marcellus", run(6).id));
assert.strictEqual(store.runs(acme, "marcellus")[0].seen, 7);

// Corrupted entries are dropped on read, not thrown.
const key = [...storage.map.keys()].find((k) => k.endsWith("/projects/marcellus/runs"));
storage.setItem(key, "{not json");
assert.deepStrictEqual(store.runs(acme, "marcellus"), []);
storage.setItem(key, JSON.stringify([run(1), { id: 3 }, "x", run(2)]));
assert.deepStrictEqual(store.runs(acme, "marcellus").map((r) => r.seen), [1, 2]);
storage.setItem("merci/v1/tenants", "[{\"id\": \"BAD ID\", \"name\": \"x\"}]");
assert.deepStrictEqual(store.tenants().map((t) => t.id), ["local"]);

// A store that fills keeps the newest half; one that refuses keeps nothing.
const small = memory();
const limited = merciStore({ getItem: small.getItem, setItem: (k, v) => {
  if (String(v).length > 20000) throw new Error("QuotaExceededError");
  small.setItem(k, v);
} });
let dropped = 0;
for (let n = 1; n <= 40; n++) {
  const result = limited.add("local", "marcellus", run(n));
  assert.ok(result.stored && result.added, `run ${n}`);
  dropped += result.dropped;
}
assert.ok(dropped > 0 && limited.runs("local", "marcellus").length + dropped === 40);
assert.strictEqual(limited.runs("local", "marcellus").at(-1).seen, 40);
const refusing = merciStore({ getItem() { throw new Error("SecurityError"); }, setItem() { throw new Error("SecurityError"); } });
assert.deepStrictEqual(refusing.tenants().map((t) => t.id), ["local"]);
assert.deepStrictEqual(refusing.add("local", "marcellus", run(1)), { added: false, stored: false, dropped: 0 });
assert.deepStrictEqual(merciStore(null).runs("local", "marcellus"), []);

// Identifiers that are not strings are discarded, never coerced: an object
// whose toString is null would throw.
const odd = memory();
const oddStore = merciStore(odd);
odd.setItem("merci/v1/tenants", "[{\"id\":{\"toString\":null},\"name\":\"x\"},{\"id\":\"ok\",\"name\":\"Ok\"}]");
assert.deepStrictEqual(oddStore.tenants().map((t) => t.id), ["local", "ok"]);
odd.setItem("merci/v1/tenant", "{\"toString\":null}");
assert.strictEqual(oddStore.current(), "local");
odd.setItem("merci/v1/tenants/local/projects/marcellus/runs",
  JSON.stringify([{ ...run(1), id: { toString: null } }, run(2)]));
assert.deepStrictEqual(oddStore.runs("local", "marcellus").map((r) => r.seen), [2]);
assert.deepStrictEqual(oddStore.runs({ toString: null }, "marcellus"), []);
assert.strictEqual(merciValidRun({ ...run(3), id: { toString: null } }), false);

// Changes through merciLocked run one at a time; without it, two changes
// that each read, wait, and write back lose one.
(async () => {
  let tail = Promise.resolve();
  const locks = { request(name, options, change) {
    assert.strictEqual(options.mode, "exclusive");
    const result = tail.then(change);
    tail = result.catch(() => {});
    return result;
  } };
  let count = 0;
  const bump = async () => {
    const seen = count;
    await new Promise((resolve) => setTimeout(resolve, 5));
    count = seen + 1;
  };
  await Promise.all([merciLocked(locks, bump), merciLocked(locks, bump)]);
  assert.strictEqual(count, 2);
  count = 0;
  await Promise.all([bump(), bump()]);
  assert.strictEqual(count, 1, "unserialized changes lose one");
  assert.strictEqual(await merciLocked(undefined, () => "direct"), "direct");
})().catch((error) => {
  console.error(error);
  process.exit(1);
});
"#,
        &marcellus_status(),
    );
}
