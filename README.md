![MerCI](assets/banner.jpg)

*Proof-oriented CI, project auditing, and verifiable evidence for Rust and Lean.*

Continuous integration built for software whose guarantees are mathematical,
not just tested.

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

MerCI is built by [Lupum](https://lupum.io) as a standalone verification and
assurance backbone—for the [Lupum](https://github.com/LupumLabs/lupum) and
[Marcellus](https://github.com/LupumLabs/marcellus) ecosystems, and for any
team shipping Rust and Lean together. Over time, MerCI is growing toward:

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
  and `syn`—flagging `unsafe` code, `build.rs` scripts, manifest redirections,
  `#[path]` routing, stray Python/shell scripts (`forbid_scripts`), untracked
  research-query IDs (`forbid_rq_refs`), detached crates (`extra_roots`), and
  optional zero-external-dependency or release-inventory violations.
- **Static Lean boundary checking (`merci lean`):** Loads Lean 4 Lake
  workspaces and their direct-import graphs *without running Lean*, verifying
  declarative lane and import-boundary policies in milliseconds.
- **Pinned Rust → Lean extraction (`merci capture`):** Reads
  `proofs/capture.toml`, verifies SHA-256-pinned Charon, Aeneas, and nightly
  `rustc` toolchains, and runs isolated Lean extraction (`check` or atomic
  locked `write`).
- **Declarative verification suites (`merci verify`):** Runs named suites from
  `proofs/verify.toml` composing hygiene, Lean boundary checks, `cargo fmt`,
  `cargo clippy`, `cargo doc -D warnings`, `cargo test`, standalone
  `rustc --test`, capture verification, and hermetic Lean 4 Lake builds—with
  optional structured local receipts (`merci.verify.receipt.v1`) or pinned
  Helen supervision (`merci verify helen`).
- **Separated evidence pinning & checking (`merci pin`, `merci check`, `merci validate`):**
  Pins exact project revisions and file digests in a standalone evidence tree,
  runs configured checkers against sibling checkouts, and records results for
  downstream claim evaluation via [`wills`](https://crates.io/crates/wills).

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
merci capture list --repo-root "$CHECKOUT"
merci verify list --repo-root "$CHECKOUT"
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
```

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
- An open Lean proof can still yield a zero exit code from Lake—always require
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
  local receipt attests observation on a trusted runner—it does not replace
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
| **`merci`** | Main CLI and library (`audit`, `capture`, `hygiene`, `verify`) |
| [**`mercies`**](https://github.com/LupumLabs/merci/blob/main/mercies/README.md) | Static Lean 4 Lake workspace reader and direct-import boundary checker |
| [**`merciful`**](https://github.com/LupumLabs/merci/blob/main/merciful/README.md) | Connected Lean proof components (*forests*) and missing integration *bridges* between related proofs |
| [**`merciless`**](https://github.com/LupumLabs/merci/blob/main/merciless/README.md) | Claim dependency cones, unused Lean declarations, and `sorry` blockers ranked by affected claims |
| [**`merci-ui`**](https://github.com/LupumLabs/merci/blob/main/merci-ui/README.md) | Static site renderer for MerCI evidence workspaces |
| [**`titania`**](https://crates.io/crates/titania) | RFC 8785 canonical JSON and RFC 9162 history-tree commitments (external crate) |
| [**`wills`**](https://crates.io/crates/wills) | Slim read-only claim, reliance, and staleness evaluation over MerCI records (external crate) |

The repository ships a self-contained Marcellus evidence tree so `validate` and
site tests work standalone without a Lupum checkout.

---

## Development & Formal Experiments

```sh
cargo test --locked --workspace
cargo run --locked --bin merci -- verify run hygiene
cargo test --locked -p mercies --test oracle
MERCI_LEAN=/absolute/path/to/lean cargo test --locked -p mercies --test oracle -- --ignored
```

To test Helen parity from a matching Helen checkout:

```sh
MERCI_TEST_BIN=/path/to/merci cargo test --test elenchus_flow merci_parity -- --include-ignored
```

See the [formal Lean experiments](https://github.com/LupumLabs/merci/blob/main/tests/formal/README.md)
for the mechanized model of declaration correspondence, fragment completion,
and what checker records can (and cannot) establish.

## License & Commercial Licensing

MerCI is licensed under [GNU AGPL version 3 only](LICENSE).

Commercial dual-licensing is available—contact **licensing@lupum.io**.
