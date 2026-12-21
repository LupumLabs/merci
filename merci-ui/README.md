# merci-ui

`merci-ui` renders two kinds of zero-backend static assurance sites:

1. **`merci.dev` project pages (`merci-ui site`):** Renders claims, checks,
   and proof graphs of every public Merci project as searchable static HTML and
   `status.json` documents. It reads what `wills` evaluates and changes nothing.
2. **Proof-carrying receipt ledger explorers (`merci-ui ledger`):** Verifies an
   RFC 9162 receipt ledger (with optional pinned checkpoint, declarative release
   policy, and multi-receipt quorum policy) and emits deterministic static HTML,
   JSON, and offline proof bundles with client-side WebCrypto SHA-256
   verification.

## Usage

```sh
# Render every public project in a Merci evidence tree
merci-ui site --out <dir>
merci-ui site --out <dir> --compare marcellus=<rev>

# Render a verified RFC 9162 receipt ledger explorer
merci-ui ledger --ledger <ledger-dir> --out <dir> \
  [--checkpoint <file>] [--policy <file>] [--quorum-policy <file>] \
  [--candidate-tree <oid>] [--base-head <oid>] [--title <text>]
```

Run it from the workspace with `cargo run --locked -p merci-ui --`.
`--compare` reads the pin at `<rev>` from the project's Git objects, never its
working tree.

## Ledger Explorer Artifacts & Browser Verification

`merci-ui ledger` writes a self-contained static directory containing:

- `index.html`, `style.css`, `merci.js`: Collapsible, script-optional explorer
  committing SHA-256 digests and byte lengths on `<main>` (`data-ledger-json-sha256`,
  `data-checkpoint-sha256`, and optional `data-consistency-proof-sha256`,
  `data-quorum-policy-sha256`, `data-quorum-bundle-sha256`).
- `ledger.json`: Verified ledger snapshot, counts, optional policy/quorum
  summaries, and per-entry inclusion proofs.
- `checkpoint.json` (and `consistency.proof.json` when a non-trivial
  `--checkpoint` is verified): Standalone `merci.ledger.checkpoint.v1` and
  `merci.ledger.consistency_proof.v1` artifacts compatible with `merci ledger`.
- `policy.json`, `quorum-policy.json`, and `quorum.bundle.json` (when enabled):
  Published release gate policies and admitting multi-receipt quorum bundles.
- `receipt-<index>.bundle.json`: One standalone `merci.ledger.audit_bundle.v1`
  file per committed receipt.

In any secure browser context (`https` or `localhost`), `merci.js` provides
zero-dependency WebCrypto SHA-256 verification matching Rust and Lean 4:

- **Commitment verifier:** Recomputes every receipt's RFC 8785 canonical JSON
  leaf hash, verifies RFC 9162 inclusion and consistency proofs, enforces
  optional root/tree pins, and evaluates published or locally uploaded
  `merci.ledger.policy.v1` policies.
- **Release Quorum verifier:** Verifies published or locally uploaded
  `merci.ledger.quorum_bundle.v1` bundles and `merci.ledger.quorum_policy.v1`
  policies with exact distinct-run matching.
- **Gossip & Split-View Audit:** Audits `checkpoint.json`, optional
  `consistency.proof.json`, and locally uploaded observer checkpoints and
  consistency proofs to detect split-view equivocation, proof-endpoint
  conflicts, and unlinked timeline gaps.

## Tests

- `tests/committed.rs` renders the committed Merci tree and checks the chain,
  the open `sorry`, the stale set, and the `status.json` digest.
- `tests/script.rs` runs the pure search/diff/store parts of `merci.js` under
  Node.
- `tests/ledger_ui.rs` runs end-to-end CLI publish safety tests and Rust-vs-Node
  WebCrypto differential tests for inclusion, consistency, single-receipt
  policies, multi-receipt quorums, and multi-checkpoint gossip auditing.
