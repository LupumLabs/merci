# Changelog

All notable changes to MerCI are documented in this file.

## [0.3.0] - 2026-12-20

### Added

#### Lake-less Parallel Lean 4 Builds & Proof-Trust Auditing
- Declarative `[suite.<name>.lean_modules]` verification check in
  `proofs/verify.toml` with canonical topological closure (`mercies::lean::roots`),
  bounded parallel compilation (`merci::lean_build`), serial-equivalent failure
  attribution, `exclude`, `bind_externals`, and `merci verify plan`.
- Content-addressed Lean build cache (`merci verify run --lean-cache DIR`) with
  atomic publication and `--skip-cache-get` provenance tracking.
- Static Lean 4.31 proof-trust auditing (`mercies::lean::trust`) in single-pass
  Lake and Lake-less boundary policies, plus a linear-time Tarjan theorem-axiom
  sweep emitting compiled module digests and theorem axiom sets in `verify`
  outcomes.

#### Tamper-Evident RFC 8785 / RFC 9162 Receipt Ledger (`merci ledger`)
- Crash-safe, append-only receipt ledger built on `titania` with 20 CLI
  subcommands: `init`, `append`, `verify`, `checkpoint`, `log`, `show`, `sync`,
  `diff`, `prove`, `consistency`, `verify-proof`, `verify-consistency`,
  `splice-consistency`, `verify-chain`, `export-bundle`, `verify-bundle`,
  `gate`, `gate-quorum`, `verify-quorum`, and `gossip`.
- Direct ledger recording from verification runs via
  `merci verify run ... --receipt FILE --run-id HEX64 --ledger DIR`.
- Atomic anti-rollback checkpoint ratcheting (`merci.ledger.checkpoint.v1`) and
  verified suffix replication (`sync`) / prefix comparison (`diff`).
- Self-contained offline audit bundles (`merci.ledger.audit_bundle.v1`) and
  power-of-two consistency proof splicing / bounded multi-hop chain
  verification (`merci.ledger.consistency_proof.v1`).
- Declarative single-receipt release policy gates (`merci.ledger.policy.v1`,
  `merci ledger gate`) enforcing disposition, verified consistency, Git OID
  pins, manifest/producer allowlists, host allowlists, duplicate-step refusal,
  and required executed steps.
- Declarative multi-receipt quorum release policies
  (`merci.ledger.quorum_policy.v1`, `merci.ledger.quorum_bundle.v1`,
  `merci ledger gate-quorum`, `merci ledger verify-quorum`) with exact
  Pigeonhole-truncated Kuhn bipartite matching for distinct-run witness
  assignment and uniform subject (`candidate_tree` / `base_head` / manifest)
  checks.
- Offline multi-checkpoint gossip auditing and split-view equivocation
  detection (`merci ledger gossip`) distinguishing direct observation
  equivocation (`equivocation`) from unauthenticated proof-endpoint
  disagreements (`proof_conflict`) and unlinked intervals (`incomplete`).

#### Mechanized Lean 4.31 Soundness Suite (`suite.ledger-proofs`)
- Seven pure Lean 4.31 core modules under `lean/Merci/Ledger/` (5,897 lines,
  zero `sorry`, zero external Lean dependencies, standard core axioms only)
  with 64 axiom-audited theorems wired into `proofs/verify.toml`:
  - `Merci.Ledger.Receipt`: receipt disposition admission and uniqueness.
  - `Merci.Ledger.Protocol`: append-only extension, crash-safe head swing,
    anti-rollback ratchets, and verified sync.
  - `Merci.Ledger.Merkle`: RFC 9162 Merkle injectivity, bit-level inclusion and
    consistency verifier equivalence, and power-of-two proof splicing.
  - `Merci.Ledger.Soundness`: end-to-end audit bundles, consistency chains, and
    retroactive receipt immutability.
  - `Merci.Ledger.Policy`: single-receipt policy soundness and monotonicity.
  - `Merci.Ledger.Gossip`: split-view and proof-conflict rejection, gossip
    linearity, and completeness.
  - `Merci.Ledger.Quorum`: multi-receipt quorum soundness, distinct-run
    enforcement, uniform subject, and monotonic tightening.
- Cross-runtime Rust-vs-Lean 4.31 differential oracles in `tests/formal_lean.rs`
  covering receipt admission, RFC 9162 inclusion/consistency, audit bundles,
  policy gates, gossip linearity, and multi-receipt quorums.

#### Zero-Dependency Browser Ledger Explorer (`merci-ui ledger`)
- Static proof-carrying explorer emitting `index.html`, `style.css`, `merci.js`,
  `ledger.json`, `checkpoint.json`, optional `consistency.proof.json`,
  `policy.json`, `quorum-policy.json`, `quorum.bundle.json`, and per-entry
  `receipt-<n>.bundle.json` artifacts with `<main>` SHA-256 and byte-length
  commitments.
- Pure WebCrypto SHA-256 browser verifiers in `merci-ui/src/merci.js` for
  RFC 9162 inclusion and consistency proofs, single-receipt policies,
  multi-receipt quorums, and multi-checkpoint split-view gossip auditing,
  tested against Rust via Node 20 WebCrypto differential suites.

### Changed
- `merci_ui::render_ledger` now returns
  `Result<Vec<(RelPath, String)>, LedgerError>` and validates title length
  (`MAX_LEDGER_TITLE_BYTES`), snapshot head/consistency coherence, and encoded
  `ledger.json` size (`MAX_LEDGER_VIEW_BYTES = 256 MiB`).
- Companion crates `merciful` and `merciless` bumped to `0.1.1` to depend on
  `merci 0.3.0`, ship updated plain-English package descriptions, and include
  the PyPI sdist `LICENSE` packaging fix.

### Security & Invariants
- All Rust crates continue to enforce `#![forbid(unsafe_code)]`, `build = false`,
  strict symlink-free file handling, private directory locking, and zero new
  external cryptographic dependencies.
- Both Rust and browser JSON parsers enforce strict integer-only RFC 8785 /
  RFC 8259 parsing (rejecting duplicate keys, floats, exponents, `-0`, BOMs,
  trailing bytes, and excessive nesting/node budgets) with bounded input byte
  limits.
- Browser fetch handlers in `merci-ui/src/merci.js` additionally enforce
  bounded streaming reads with `AbortController` cancellation and SHA-256
  commitments against `<main>` metadata.
