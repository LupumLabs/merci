# Which revision did the checker run on?

The project has one required implementation claim, `KEEP` on a 64-bit target.
Its only support needs both the `MODEL` theorem and the generated
correspondence. The Rust function is `pub fn keep(x: bool) -> bool { x }`
followed by a newline. The [integration test](../certification.rs) creates
two commits of that same tree, using fixed author and committer metadata.

| Step | Pin | Last run | Wills 0.1.1 standing | First review still applies |
| --- | --- | --- | --- | --- |
| Check both pieces | `e60ba81f7b8b` | First commit | supported | Yes |
| Move only the pin | `40574401e82c` | First commit | supported | No |
| Rerun both pieces | `40574401e82c` | Second commit | supported | No |

The last two rows have **identical evidence bytes**, including both records.
The table uses abbreviated hashes for display. The test compares full IDs.
Schema 1 records bind input and output digests and a definition that includes
the tool configuration. They carry no per-run revision. Wills can correctly
reuse evidence about the same bytes. A reader cannot deduce a new execution
from those bytes, even if it hashes the entire directory.

The fixture stands in for an independently reviewed generation. The test
requires the requested revision to match both the reviewed and current pins,
the exact required selection, unchanged manifest bytes, Wills support, and
equality of the parsed pins, records and observed file digests. Changing just
the claim statement or the reported Lean version can preserve Wills standing
and still lose approval. In production the author must have no write access
to the review or its selection. A fixture in a source checkout cannot provide
that authority.

## Replay

From the repository root, run the ordinary cases with Git and the Rust toolchain.

```sh
cargo test --locked -p merci --test certification
cargo run --locked --bin merci -- --root tests/certification validate
wills --root tests/certification status identity --pointer-width 64
```

The last command is optional and uses the separate Wills 0.1.1 CLI. Its
`status` exit code answers whether all declared evidence is current. A
current open proof can give zero for both `merci check` and `wills status`.
An unrelated stale record can also make `status` fail. `wills evidence`
explains a claim. Neither operation takes a required revision and set of
claims under the MerCI evidence lock.

The opt-in test requires the macOS tool pins in
[project.toml](projects/identity/project.toml), the pinned nightly and a
built Lake host with the [recorded tool identities](projects/identity/records/prove.json),
including the exact Lean build. The committed results were produced with Charon, Aeneas
and Lean 4.31.0. Only the initial disposable extraction used
`--write-generated`. Replay uses comparison mode, compares both runs with the frozen records, then
opens the proof in the private copy and checks the exit code and standing.

```sh
MERCI_AENEAS_ROOT=/path/to/aeneas MERCI_LEAN_HOST=/path/to/host \
  cargo test --locked -p merci --test certification -- --ignored
```

The interruption test pauses a cooperating writer after one replacement
and leaves an incomplete temporary record. A concurrent reader gets a busy
error. After the writer drops its lock, Wills reports drift. Locks do not
establish batch completion after a crash. A skipped run leaving every old
byte intact is indistinguishable from a successful identical rerun.

## Limits of observation

Run [Provenance.lean](../formal/Provenance.lean) with Lean 4.31.0, without Lake.

```sh
lean -DwarningAsError=true tests/formal/Provenance.lean
```

Fix all visible evidence and let the origin of each record vary independently.
For any policy preserved by establishing more origins, `certain_iff_witnessed`
proves that the strongest sound answer uses just the independently witnessed
origins at the requested pin. `no_run_receipt` rules out inferring even one
such run from the snapshot alone. This models equal observations. It does
not prove properties of the Rust loader or the checkers.

There is a precise limit to treating each record independently.
`exact_iff_feasible` proves that intersecting all feasible sets of established
origins preserves every positive policy exactly when the intersection itself
is feasible. For example, a trusted batch receipt might guarantee that either
a direct check ran or both translation and proof ran. No single record is
guaranteed, yet the implementation has a complete route in every case.
Preserve the disjunction when designing such receipts.

The [finite history model](../formal/README.md#what-a-partial-publication-can-establish)
proves which combinations suffice for current positive policies. Keep the
underlying histories if later receipts may rule some out. A history that
is redundant today can be the only one consistent with a later receipt.

## Proposed read-only result

A possible `merci judge PROJECT --revision FULL --pointer-width N --require CLAIM ...`
would return one JSON document with `schema: 1`, project, requested and
observed revisions, target, generation identifier and a standing per required
claim. Include blocking evidence IDs with freshness, drift, applicability
and verdict. Read the full snapshot under one shared lock. Bind the identifier
to the manifest, pin, records and observed file digests using an unambiguous
versioned encoding. A steward must compare the entire request and generation
against an independently approved value.

| Proposed exit | Meaning |
| --- | --- |
| 0 | The revision matches and every requested claim is supported at that target |
| 1 | Revision mismatch or a required claim lacks support |
| 2 | Invalid input, empty selection, unknown claim or unreadable evidence |
| 75 | Busy workspace, retry the whole read |

This proposal changes no command. Zero would establish standing only.
If a release requires fresh execution, the steward must separately attest
the completed checks for this revision and generation. Whether to allow
explicit reuse of unchanged evidence is a release policy decision.
