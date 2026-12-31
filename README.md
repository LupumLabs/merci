![MerCI](https://raw.githubusercontent.com/LupumLabs/merci/main/assets/banner.jpg)

*Proof-oriented CI, project auditing, and verifiable evidence for Rust and Lean.*

Continuous integration built for software whose guarantees are mathematical,
not just tested.

> **Standalone Use & Dependencies (`std`, `#![forbid(unsafe_code)]`, `AGPL-3.0-only`):**
> Use `merci` standalone via `cargo install merci` for declarative verification suites, static Lean 4 import-boundary audits, and RFC 9162 receipt ledgers.
> Workspace crates: `merci` (CLI runner), `mercies` (static Lean 4 workspace/trust auditor), `merciful` (proof-graph gap analyzer), `merciless` (claim-cone/sorry auditor), and `merci-ui` (static assurance pages); permissive sibling dependencies: `titania` (RFC 8785 canonical JSON and RFC 9162 Merkle trees) and `wills` (claim reliance and staleness evaluator).

---

## Why MerCI

Conventional CI answers a weak question: *did a script exit zero on whatever
happened to be in the workspace?* For formally verified code, that isn't
enough. A green build log won't tell you whether:

- an unguarded `axiom`, `sorry`, or illicit cross-layer import quietly entered
  the proof tree;
- a generated Lean model drifted from the Rust code it claims to represent;
- a `build.rs`, `.cargo/config.toml` patch, or ad-hoc shell script silently
  altered what was checked; or
- the commit you are shipping is actually the revision that produced the
  passing result.

MerCI treats verification as **auditable evidence**, not disposable CI logs.
It replaces per-repository shell and Python verification glue with a single
pure-Rust tool that enforces static boundaries, pins extraction toolchains,
records structured receipts, and keeps the *proof of process* cleanly separated
from the *mathematical proofs themselves*.

## Long-Term Direction

`LupumLabs/merci` is the `AGPL-3.0-only` monorepo from
[Lupum](https://lupum.io) for proof-oriented CI, commit review gates, and
remote execution (`merci`, `helen`, and `halina`). This checkout currently
ships the `merci` `v0.3.0` workspace; `helen` (verification and review gate)
and `halina` (deterministic execution planner and Kubernetes adapter) sync into
this monorepo on their release cadence. Crates across `merci`, `wolfgang`, or
`marcellus` can opt into `--features lupum` to expose a `lupum::Component`
without bringing AGPL obligations into the permissive `LupumLabs/lupum` core.

Over time, MerCI is growing toward:

- **Zero-script formal CI:** Replacing bespoke bash/Python verification
  pipelines with declarative `proofs/verify.toml` and `proofs/capture.toml`
  manifests enforced by one deterministic binary.
- **End-to-end Rust ↔ Lean provenance:** Connecting source-capability audits,
  pinned Charon/Aeneas extraction, static Lean import-boundary graphs, and
  declaration-correspondence checks into one continuous chain.
- **Cryptographic evidence & separation of duties:** Keeping evidence records,
  revision pins, and history-tree commitments (`titania` / `wills`) outside the
  checked repository so reviews, builds, and release approvals stay auditable.
- **Supervised execution for humans and agents:** Pairing declarative suites
  with pinned external executors (`helen`) so automated workflows and AI agents
  can iterate rapidly without being trusted to grade their own homework.

---

## What MerCI Does Today

- **Workspace hygiene (`merci hygiene`):** Parses Cargo manifests,
  `.cargo/config.toml`, `Cargo.lock`, Rust sources, and doctests with `toml`
  and `syn`, flagging `unsafe` code, `build.rs` scripts, manifest redirections,
  `#[path]` routing, stray Python/shell scripts (`forbid_scripts`), untracked
  research-query IDs (`forbid_rq_refs`), detached crates (`extra_roots`), and
  optional zero-external-dependency or release-inventory violations.
- **Static Lean boundary & proof-trust auditing (`merci lean`):** Loads Lean 4
  Lake workspaces and Lake-less source roots (`--source-root`, `--exclude`)
  *without running Lean*, checking declarative lane/import-boundary policies
  and Lean 4.31 proof-trust rules (`sorry`, custom `axiom`, unsafe/implemented_by
  escapes, and unsound metaprogramming primitives) in a single pass.
- **Lake-less parallel Lean 4 builds & axiom sweeps (`merci verify`):**
  Compiles declarative `[suite.<name>.lean_modules]` closures in canonical
  import order with bounded parallelism, serial-equivalent failure attribution,
  declarative `bind_externals` rewriting, content-addressed `--lean-cache`, and
  a linear-time Tarjan theorem-axiom sweep verifying every pinned theorem uses
  only standard core axioms.
- **Pinned Rust -> Lean extraction (`merci capture`):** Reads
  `proofs/capture.toml`, verifies SHA-256-pinned Charon, Aeneas, and nightly
  `rustc` toolchains, and runs isolated Lean extraction (`check` or atomic
  locked `write`).
- **Tamper-evident receipt ledger & release gates (`merci ledger`):** Records
  RFC 8785 canonical JSON receipts (`merci.verify.receipt.v1`) in a crash-safe,
  append-only RFC 9162 Merkle history tree (`titania`) with 20 subcommands:
  checkpoint ratcheting, verified `sync`/`diff`, inclusion and consistency proof
  export, consistency proof splicing and multi-hop chain verification,
  self-contained offline audit bundles, declarative single-receipt release
  policies (`gate`), multi-receipt quorum release policies with exact Kuhn
  bipartite distinct-run matching (`gate-quorum`), and offline multi-checkpoint
  split-view equivocation detection (`gossip`).
- **Mechanized Lean 4.31 ledger soundness proofs (`suite.ledger-proofs`):**
  Seven pure Lean 4.31 core modules (`lean/Merci/Ledger/*.lean`, 5,897 lines,
  zero `sorry`, zero external Lean dependencies, standard core axioms only)
  with 64 axiom-audited theorems proving receipt admission, crash-safe commits,
  bit-level RFC 9162 verifier equivalence, audit bundles, policy monotonicity,
  gossip linearity, and multi-receipt quorum soundness, cross-checked against
  Rust via differential Lean 4.31 oracles.
- **Zero-dependency browser ledger explorer (`merci-ui ledger`):** Renders any
  verified ledger into deterministic static HTML + JSON + self-contained proof
  artifacts (`ledger.json`, `checkpoint.json`, `consistency.proof.json`,
  `policy.json`, `quorum-policy.json`, `quorum.bundle.json`, and
  `receipt-<n>.bundle.json`) with an embedded WebCrypto SHA-256 verifier for
  inclusion proofs, consistency proofs, single-receipt policies, multi-receipt
  quorums, and multi-observer split-view gossip.
- **Separated evidence pinning & checking (`merci pin`, `merci check`, `merci validate`):**
  Pins exact project revisions and file digests in a standalone evidence tree,
  runs configured checkers against sibling checkouts, and records results for
  downstream claim evaluation via [`wills`](https://crates.io/crates/wills).

```text
proofs/verify.toml ──► merci verify run (--receipt --run-id --ledger)
                            │
                            ▼
                 RFC 8785 / RFC 9162 Ledger (titania)
                  ├── merci ledger checkpoint / sync / diff / prove / consistency
                  ├── merci ledger gate (single-receipt release policy + audit bundle)
                  ├── merci ledger gate-quorum (multi-receipt Kuhn distinct-run quorum)
                  ├── merci ledger gossip (multi-checkpoint split-view detector)
                  └── merci-ui ledger ──► static HTML + JSON + WebCrypto SHA-256 verifier
                            ▲
              7 Lean 4.31 modules, 64 axiom-audited theorems (zero sorry)
```

---

## Quick Start

Requires Rust **1.98** or later. Install from crates.io or from a local
checkout:

```sh
cargo install --locked merci
merci --version
merci --help
```

From a local checkout:

```sh
cargo build --locked --bin merci
cargo run --locked -- validate
cargo install --locked --path .
```

### Checking a Repository Directly

```sh
merci hygiene --repo-root "$CHECKOUT" --json
merci lean --workspace "$CHECKOUT/proofs" --json
merci lean --source-root "$CHECKOUT/lean" --source-root "$CHECKOUT/tests/formal" --exclude Aeneas --exclude Completion.Kernel --policy "$CHECKOUT/proofs/formal-boundary.toml" --json
merci capture list --repo-root "$CHECKOUT"
merci verify list --repo-root "$CHECKOUT"
merci verify plan --all --repo-root "$CHECKOUT"
merci verify run default --repo-root "$CHECKOUT"
```

When `<repo-root>/proofs/verify.toml` exists, `merci hygiene` automatically
loads its `[hygiene]` policy (CLI flags such as `--forbid-scripts`,
`--allow-script-prefix`, `--zero-deps`, or `--manifest` layer on top).

### Example `proofs/verify.toml`

A single declarative manifest replaces ad-hoc CI scripts:

```toml
[hygiene]
forbid_unsafe = true
forbid_build_scripts = true
forbid_manifest_redirections = true
forbid_path_attrs = true
forbid_scripts = true
forbid_rq_refs = true
allowed_script_prefixes = ["bindings/py"]

[suite.rust]
hygiene = true
lean_boundary = { workspace = "proofs", policy = "proofs/boundary-policy.toml" }
cargo_fmt = true
cargo_clippy = true
cargo_doc = true
cargo_test = true

[suite.default]
hygiene = true
lean_boundary = { workspace = "proofs", policy = "proofs/boundary-policy.toml" }
cargo_fmt = true
cargo_clippy = true
cargo_doc = true
cargo_test = true
captures_all = true

[suite.default.lean]
dir = "proofs"

[suite.formal.lean_modules]
roots = ["lean", "tests/formal"]
all = true
exclude = ["Aeneas", "Completion.Kernel"]
toolchain = "leanprover/lean4:v4.31.0"
boundary_policy = "proofs/formal-boundary.toml"
theorems = ["Merci.Correspondence.audit_iff"]
```

### Tamper-Evident Receipt Ledger, Release Gates & Browser Explorer

MerCI can append verified receipts directly into an append-only RFC 9162 Merkle
ledger, gate releases on single-receipt or multi-receipt quorum policies, audit
multiple observer checkpoints for split-view equivocation, and publish a static
WebCrypto-verifiable explorer:

```sh
# 1. Initialize a private ledger and record a verification receipt directly.
merci ledger init "$LEDGER"
merci verify run ledger-proofs --repo-root "$CHECKOUT" \
  --receipt "$EVIDENCE/run1.receipt.json" --run-id "$(openssl rand -hex 32)" \
  --ledger "$LEDGER"

# 2. Ratchet an external checkpoint and verify append-only consistency later.
merci ledger checkpoint "$LEDGER" --out "$CHECKPOINTS/ci.checkpoint.json"
merci ledger verify "$LEDGER" --checkpoint "$CHECKPOINTS/ci.checkpoint.json"

# 3. Gate a release on a single-receipt policy or a multi-receipt quorum policy.
merci ledger gate "$LEDGER" --policy release-policy.toml \
  --checkpoint "$CHECKPOINTS/ci.checkpoint.json" \
  --export-bundle "$EVIDENCE/release.audit.json"

merci ledger gate-quorum "$LEDGER" --policy quorum-policy.toml \
  --checkpoint "$CHECKPOINTS/ci.checkpoint.json" \
  --export-bundle "$EVIDENCE/release.quorum.json"

# 4. Audit independent observer checkpoints and consistency proofs for split views.
merci ledger gossip \
  --checkpoint mirror-a.checkpoint.json \
  --checkpoint mirror-b.checkpoint.json \
  --proof consistency-a-to-b.json --require-complete

# 5. Render a zero-backend static explorer with client-side WebCrypto SHA-256 verification.
cargo run --locked -p merci-ui -- ledger \
  --ledger "$LEDGER" --out "$SITE_OUT" \
  --checkpoint "$CHECKPOINTS/ci.checkpoint.json" \
  --policy release-policy.toml \
  --quorum-policy quorum-policy.toml \
  --title "Release Ledger"
```

### Formal Verification of the Ledger (`suite.ledger-proofs`)

Run `merci verify run ledger-proofs` (requires Lean `v4.31.0` via `elan`) to
compile and axiom-audit all seven pure Lean 4.31 core modules under
`lean/Merci/Ledger/` (5,897 lines, zero `sorry`, zero external Lean
dependencies, standard core axioms only):

| Module | Audited Theorems | Formalized Invariants |
| :--- | :---: | :--- |
| `Merci.Ledger.Receipt` | 6 | Disposition admission (`passed` / `incomplete` / `failed`), producer soundness, uniqueness |
| `Merci.Ledger.Protocol` | 9 | Append-only prefix extension, crash-safe head swing, anti-rollback ratchets, verified sync |
| `Merci.Ledger.Merkle` | 17 | RFC 9162 tree injectivity, bit-level inclusion & consistency equivalence, proof splicing |
| `Merci.Ledger.Soundness` | 11 | End-to-end audit bundles, consistency chains, retroactive receipt immutability |
| `Merci.Ledger.Policy` | 8 | Single-receipt policy soundness, duplicate-step checks, monotonic policy tightening |
| `Merci.Ledger.Gossip` | 7 | Split-view and proof-endpoint conflict rejection, gossip linearity & completeness |
| `Merci.Ledger.Quorum` | 6 | Multi-receipt quorum soundness, distinct-run enforcement, uniform subject, monotonicity |

---

## Keeping Evidence Separate

For long-lived assurance, keep the **evidence root** (`projects/<id>/project.toml`,
pins, records, and shared Lean files under `lean/`) separate from the source
checkout being verified:

```sh
merci --root "$EVIDENCE" validate
merci --root "$EVIDENCE" pin "$PROJECT" --checkout "$CHECKOUT" --to "$REVISION"
merci --root "$EVIDENCE" --work "$SCRATCH" check "$PROJECT" --checkout "$CHECKOUT"
```

- `pin` records the target revision and file digests; review pin updates
  independently of rerunning checks.
- `check` runs configured checkers and writes evidence records. Updating shared
  generated Lean outputs requires `--write-generated`.
- An open Lean proof can still yield a zero exit code from Lake: always require
  passing claim evidence before treating a release as certified.
- Readers take a shared lock on the evidence (or proofs) directory; writers
  (`pin`, `check`, `capture write`) take an exclusive lock and fail fast if
  another writer is active.

See the [revision experiment](https://github.com/LupumLabs/merci/blob/main/tests/certification/README.md)
for a concrete demonstration of two commits with identical checker records and
which trust boundaries require independent review or job receipts.

---

## Operational Notes

### Capture Pinning & Atomicity

`merci capture write` holds an exclusive lock across all selected targets,
stages the full output set before replacing files, and rolls back earlier
replacements if a later rename fails. After a crash or forced kill, rerun the
capture before relying on its outputs.

Toolchains are pinned per host OS/architecture (including zstd and GMP shared
libraries). If the pinned Rust driver loads a bundled LLVM shared library,
declare `[toolchain.rust_llvm_sha256]` in `proofs/capture.toml` mapping each
exact loader filename to its SHA-256 from the toolchain's `lib/` directory.

### Local Verification Receipts

For a clean, staged Git candidate, `merci verify run` can emit a closed
`merci.verify.receipt.v1` JSON receipt into a fresh operator-owned directory
outside the checkout:

```sh
evidence=$(mktemp -d)
run_id=$(openssl rand -hex 32)
merci verify run default --repo-root "$CHECKOUT" \
  --receipt "$evidence/receipt.json" --run-id "$run_id"
```

- Requires both `--receipt` and `--run-id` (64 lowercase hex digits), a
  committed `HEAD`, tracked manifests, no gitlinks, and no unstaged or
  untracked modifications (ignored files excluded).
- Observes `base_head` and `candidate_tree` before and after execution,
  records the MerCI binary SHA-256, manifest digests, skip flags, and every
  ordered step (`executed`, `failed`, `blocked`, or `skipped`). Either
  `--skip-lean` or `--skip-cache-get` marks the receipt `incomplete` rather
  than `passed`.
- Never reuse a receipt directory or `run_id` across attempts. An unsigned
  local receipt attests observation on a trusted runner; it does not replace
  independent review or release authority.

### Supervised Execution with Helen (Unix)

When delegating verification to an independently installed, operator-pinned
Helen binary (`__merci-verify-v1`), MerCI verifies its canonical path, file
size (≤ 512 MiB), and SHA-256 before `exec`ing directly into Helen with no
`PATH` lookup and no fallback to `verify run`:

```sh
merci verify helen --repo-root "$CHECKOUT" \
  --executor /opt/ci/bin/helen --executor-sha256 "$HELEN_SHA256" \
  --subject 'test(cli): exercise the staged candidate'
```

Use `--command-timeout SECONDS`, `--max-lines N`, `--verbose`, and repeatable
`--pathspec PATH` as needed. Helen owns supervision, cancellation, and cleanup,
emitting a final `merci.helen.execution.v1` diagnostic line on completion
(exit `0` only on a complete pass; skipped checks or baseline debt exit `1`).

---

## Workspace Crates

| Crate | Role |
| :--- | :--- |
| **`merci`** | Main CLI and library (`audit`, `capture`, `hygiene`, `lean`, `ledger`, `verify`) |
| [**`mercies`**](https://github.com/LupumLabs/merci/blob/main/mercies/README.md) | Static Lean 4 Lake/Lake-less source loader, direct-import boundary checker, and proof-trust auditor |
| [**`merciful`**](https://github.com/LupumLabs/merci/blob/main/merciful/README.md) | Connected Lean proof components (*forests*) and missing integration *bridges* between related proofs |
| [**`merciless`**](https://github.com/LupumLabs/merci/blob/main/merciless/README.md) | Claim dependency cones, unused Lean declarations, and `sorry` blockers ranked by affected claims |
| [**`merci-ui`**](https://github.com/LupumLabs/merci/blob/main/merci-ui/README.md) | Static site renderer for MerCI evidence workspaces and WebCrypto-verifiable receipt ledgers |
| [**`titania`**](https://crates.io/crates/titania) | RFC 8785 canonical JSON and RFC 9162 history-tree commitments (external crate) |
| [**`wills`**](https://crates.io/crates/wills) | Slim read-only claim, reliance, and staleness evaluation over MerCI records (external crate) |

The repository ships a self-contained Marcellus evidence tree so `validate` and
site tests work standalone without a Lupum checkout.

### The Four `LupumLabs` Public Monorepos

| Repository | License | Scope |
| :--- | :--- | :--- |
| [**`LupumLabs/merci`**](https://github.com/LupumLabs/merci) (this repo) | `AGPL-3.0-only` | Proof-oriented CI, RFC 9162 receipt ledgers, and Lean graph tools (`merci`, `mercies`, `merciful`, `merciless`, `merci-ui`). |
| [**`LupumLabs/lupum`**](https://github.com/LupumLabs/lupum) | `MIT OR Apache-2.0` | Permissive core: 5-crate SDK/gateway (`lupum`, `lupum-plugin`, `maximum`, `maximus`, `lupi`), CRDT/messaging (`rhapsody`, `rhapsode`, `fora`), and foundational kernels (`wolves`, `beowulf`, `minerva`, `cubical`, `dogfood`, `lupo`, `hce`, `anna`, `plethos`, `titania`, `wolfgang-mcp*`). |
| [**`LupumLabs/marcellus`**](https://github.com/LupumLabs/marcellus) | `AGPL-3.0-only` | Scientific solvers, RLVR environments, ML, and simulation rendering (`max`, `navier`, `stokes`, `mhd`, `fusion`, `helena`, `chiaroscuro`). |
| [**`LupumLabs/wolfgang`**](https://github.com/LupumLabs/wolfgang) | `AGPL-3.0-only` | Aristotelian ethics/policy runtime and document/media conversion (`ethos`, `kalos`, `kalos-display`, alongside permissive `ethica`). |

---

## Development & Formal Experiments

```sh
cargo test --locked --workspace
cargo run --locked --bin merci -- verify run hygiene
cargo run --locked --bin merci -- verify run ledger-proofs
cargo test --locked -p mercies --test oracle
MERCI_LEAN=/absolute/path/to/lean cargo test --locked -p mercies --test oracle -- --ignored
cargo test --locked -p merci --test formal_lean lean_4_31 -- --ignored
```

To test Helen parity from a matching Helen checkout:

```sh
MERCI_TEST_BIN=/path/to/merci cargo test --test elenchus_flow merci_parity -- --include-ignored
```

See the [formal Lean experiments](https://github.com/LupumLabs/merci/blob/main/tests/formal/README.md)
for the mechanized model of declaration correspondence, fragment completion,
and what checker records can (and cannot) establish.

## License & Commercial Licensing

MerCI is licensed under [GNU AGPL version 3 only](https://github.com/LupumLabs/merci/blob/main/LICENSE).

Commercial dual-licensing is available; contact **licensing@lupum.io**.
