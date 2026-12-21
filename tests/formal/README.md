# What can a passing check tell its next caller?

A reusable summary has to preserve the questions its caller can ask.
The experiments vary both the evidence and the caller.

* [Provenance](Provenance.lean) fixes the observed evidence and varies the
  history. The [two-commit experiment](../certification/README.md) gives
  concrete equal observations and distinguishes approval from execution.
  [Histories](Histories.lean) keeps track of which combinations of records
  could have been established together.
* [Composition](Composition.lean) fixes two separately audited pieces and
  varies the context that links to each. [Bounded](Bounded.lean) also varies
  the resource limits. [OpenContext](OpenContext.lean) changes which contexts
  are admissible and breaks the equivalence.
* [Obligations](Obligations.lean) and [Prefix](Prefix.lean) cover coordinated
  edits where neither side of a dependency needs to pass in isolation.
  [Completion](Completion.lean), [EarlyRefusal](EarlyRefusal.lean) and
  [CompletionBounds](CompletionBounds.lean) determine when an extension
  can succeed and how early the checker can detect a contradiction.
  [IndexedScan](IndexedScan.lean) models the two indexes used during
  preparation. [RustAdapter](RustAdapter.lean) connects the extracted
  declaration, mapping and comparison passes to the
  [Rust preflight](RustPreflight.lean).
* [Residual](Residual.lean) and [Capacity](Capacity.lean) ask how much of an
  accepted piece the next caller can recover with one-reference clients.

## Replay

Use Lean 4.31.0 and a built Batteries checkout at
`fa08db58b30eb033edcdab331bba000827f9f785`, the revision recorded for
[the bundled audit](../../projects/marcellus/records/audit-lean.json).
From the MerCI root, run

```sh
export MERCI_LEAN="$HOME/.elan/toolchains/leanprover--lean4---v4.31.0/bin/lean"
export MERCI_BATTERIES=/path/to/batteries/.lake/build/lib/lean
cargo test --locked -p merci --test formal_lean replay_formal_lean_experiments -- --ignored
cargo test --locked -p merci --test composition --test fragments --test capacity --test certification
```

The test harness ([formal_lean.rs](../formal_lean.rs)) compiles the bundled
model and its soundness theorem into temporary storage, checks the experiments
with warnings as errors and prints axiom dependencies. Modules compile in the
import order MerCI reads from their headers, several at once, so no list is
kept by hand; a test that needs no Lean checks that every experiment on disk
is in that order. The caller supplies the trusted compiler and library. These
experiments add no evidence to a project.

### Replay the Rust extraction

The default replay includes ordered [alignment](Alignment.lean) and the
indexed scan. It needs only Lean and Batteries. Run
`replay_formal_rust_extraction` to check the
[committed capture](../../proofs/Completion/Kernel.lean) against fresh
extraction before replaying the machine-word proofs. The [manifest](../../proofs/capture.toml) pins the
aarch64 macOS tools, including Charon 0.1.232 and Aeneas
`daa85d7e89400fa978be83fedbc7e475a83f0889`. Use the Lean backend from that
revision. Set `MERCI_AENEAS_LEAN` to the colon-separated absolute library
paths for its built `Aeneas` module and dependencies, including Mathlib.

```sh
export MERCI_AENEAS_ROOT=/path/to/pinned/aeneas
# For a standard Lake build of the backend and its dependencies
backend="$MERCI_AENEAS_ROOT/backends/lean"
export MERCI_AENEAS_LEAN="$backend/.lake/build/lib/lean"
for lib in "$backend"/.lake/packages/*/.lake/build/lib/lean; do
    MERCI_AENEAS_LEAN="$MERCI_AENEAS_LEAN:$lib"
done
cargo test --locked -p merci --test formal_lean replay_formal_rust_extraction -- --ignored
```

Run from a stable checkout. The [capture root](../../proofs/adapter.rs)
loads the production correspondence module. The manifest strips trailing
blanks and compares both debug-assertion settings byte for byte. Capture
releases its lock before Lean starts. After editing a captured function,
run `merci capture write completion`, review the generated diff
and repeat the replay.

Aeneas emits three external declarations for Rust strings. After the capture
check, [formal_lean.rs](../formal_lean.rs) binds those exact signatures to
[RustText](RustText.lean) in a temporary copy. It rejects missing, repeated
or unexpected stubs. Use this replay for the proofs. The checked-in capture
alone leaves the primitives opaque. As with Batteries, the caller supplies
the trusted Lean libraries.

## Linking two renamings

A piece contains original and candidate declarations, a name map and a
proof that the [unbounded audit](../../lean/Merci/Correspondence/Audit.lean)
accepted them. The frontend supplies complete encodings with resolved
references. Linking appends the originals, candidates and maps in order.
The observation is just whether this combined audit accepts.

| Set for one piece | Meaning |
| --- | --- |
| S | Original declaration names |
| T | Candidate declaration names |
| F | Nonempty original references external to the piece |
| M | Both endpoints of all nonidentity renames |

`Piece.linked_iff` gives the exact rule. The two S sets must be disjoint,
as must the two T sets. Neither piece's F may intersect the other's M.
For example, renaming a provider from `old` to `new` makes an unchanged
client reference to `old` stale and can capture an external reference to
`new`. Both clients pass when audited alone.

`Piece.full_abstraction` proves the converse about information. Two accepted
pieces give the same answer in every separately accepted context exactly
when all four sets agree. A single additional declaration suffices to tell
any distinct summaries apart. The empty reference is excluded because no
valid declaration can bind it.

### Charging for resources

For a structurally valid link, add the declaration counts and the atom counts.
Add UTF-8 byte totals separately for the original, candidate and map, then
take the largest of the three sums. Taking a maximum before addition can
overcharge a link. The bijection determines the declaration count and the
map bytes from S and T. Renaming preserves atom count.

`Bounded.shared_full_abstraction` proves that the four sets plus **atom
count, original bytes and candidate bytes** characterize equality of the
bounded Boolean result. Even a one-declaration context can expose a
difference at limits where the context and both pieces each fit alone.
For instance, a very long original name with a self-reference,
renamed to a short fresh name, makes original bytes decisive.

Limits range over arbitrarily large finite naturals. At a fixed ceiling,
`Bounded.exhausted` shows that consuming the last unit of even one resource
makes every nonempty extension fail. Distinct summaries can then agree.
Refusal order, diagnostic coordinates, allocation failure and source
resolution are outside the observation. The
[Rust cross-check](../composition.rs) independently predicts acceptance for
1,600 one-declaration candidates. An empty declaration name is invalid.
An empty external reference is allowed. The 116 accepted pieces give
13,456 ordered pairs, each tested at 20 byte limits. At each limit the
linked and direct Rust audits must also return the same first error.
A property test also varies atom counts and UTF-8 payloads at the three
resource thresholds.
These finite tests cover the complete link. The
[preflight proof](#which-rust-code-is-proved) covers a separate query.

### A change in the caller changes the answer

`OpenContext.coordinated_separates` compares two opposite three-cycles on
the same names. Every independently passing context agrees on them, even
with byte and count limits. A client that changes a reference from `a` to
`b` fails alone but links with only one cycle. A cache serving coordinated
edits must retain more than the four sets and counts.

## Coordinated edits

The [Rust interface](../../src/audit/correspondence/link.rs) borrows three
slices per nonempty fragment. Keep each source, its candidate and their
map entry together. The three orders can differ. `prepare` checks coverage,
unique endpoints, resource limits, values, atom kinds, arities and local
references. An external source reference leaves a pair of names to resolve,
even when the candidate spelling agrees. Two fragments can satisfy one
another cyclically. Some prepared fragments can never be satisfied.

`link` closes one batch. A known source must point to its image. Otherwise
the names must agree and the target must remain external. To match the
direct audit's first error, linking charges declarations in order, checks
duplicate endpoints and map costs, then visits pending pairs in source
order. Mismatches name the original **map** position plus the offset of the
fragment. The [Rust tests](../fragments.rs) vary cuts, edges, map order,
faults and ceilings, and check that a successful witness borrows the exact
input records. A local preparation error refers to that fragment alone.

Three results connect the algorithms to the unbounded Lean audit.

* `Obligations.Plan.regroup` preserves the entire uncompressed open result
  under regrouping, including pending pair order. `Plan.partition` proves
  Boolean agreement for any independent permutations of the three inputs.
  Each block assumes nonempty source and full endpoint coverage.
* `Prefix.first_refusal` preserves the first failing pending occurrence,
  including any attached coordinates. Uncaptured identities and mapped
  references form a partial injection. Keep the first occurrence of each
  pair through the first incompatible demand. Nothing later can fail first.
  `Prefix.size` bounds the retained list by the smaller distinct endpoint
  count plus one.
* `Obligations.Plan.batch_compact` proves that compacting each fragment and
  resolving once against the combined map gives exactly the audit Boolean.
  These proofs concern resolved encodings. Rust tests cover the complete
  ordering of checks separately.

## Can this fragment ever pass?

`fragment.can_complete(limits)` answers in constant time whether **some**
extension of the three slices, possibly empty, could pass within the given
combined limits. The question allows arbitrary resolved records. A real
frontend may impose further constraints. Use `link` to check actual providers.

For a successfully prepared fragment, consider all reference pairs whose
source is external. `Completion.completion_iff` proves the following
conditions necessary and sufficient before imposing limits.

* Two pairs have the same source exactly when they have the same target.
  Include unchanged references. For example, `a → b` conflicts with both
  `a → a` and `b → b`. Repetitions and cycles such as `a → b → a` are legal.
* No pair uses a target already declared by the fragment. The source and
  target namespaces are separate.
* Both endpoints of each changed pair are nonempty. The unchanged empty
  reference always stays external.

`Completion.forced` shows that every successful suffix supplies each
distinct changed pair. `Completion.witness` attains that minimum with
one declaration per endpoint, each containing one empty value atom.
Unchanged references can stay external. With k required providers, add k
to the local declaration and atom counts. Add the source names' UTF-8
lengths to the original bytes, the target lengths to the candidate bytes,
and both to the map bytes. Compare the largest resulting total to the byte
ceiling. `Completion.preflight_iff` proves that the scan and these three
thresholds decide existence for every finite budget. In Rust, a minimum
that overflows `usize` exceeds every representable ceiling.

### Preserving the first refusal

`prepare` keeps the first occurrence of each distinct viable pair except
the empty identity. At the first contradiction it saves just the map and
atom coordinates and stops collecting pairs. It still checks all remaining
local structure. `EarlyRefusal.first_impossible` characterizes the cut and
`required_kept` identifies the providers counted by a successful scan.

`link` charges only actual inputs. Duplicates and budget errors retain
precedence. It resolves the earlier pairs before reporting the saved
coordinates (`first_diagnostic`). For example, a demand for `a → b` followed
by `a → c` is impossible. Without a provider the first pair fails. With an
`a → b` provider the second fails. A single fragment whose actual charges fit
can compare retained names directly without rebuilding indexes (`standalone`).

The [finite Rust cross-check](../fragments.rs) fixes a local `l → t` and
enumerates 400 two-pair inputs, 34 provider maps including the empty one,
and five budgets. It compares existence with the preflight and every
linked result, including the first error, with a direct audit. A property
test varies longer streams of identities, repetitions, cycles and UTF-8
spellings, checking the least providers at and below each threshold.

### Which Rust code is proved?

[RustAdapter.refinement](RustAdapter.lean) starts from valid UTF-8 records
encoding a successfully summarized block and successful executions of the
[extracted passes](../../src/audit/correspondence/traversal.rs) with modeled
collection callbacks. It yields **one cache for all word-sized budgets**.
The extracted query returns true exactly when some suffix of resolved
records passes the bounded audit.

1. [RustFold](RustFold.lean) proves that a successful traversal visits
   every position in order. [RustCharges](RustCharges.lean) derives atom
   and byte totals, the individual declaration charges and the two charges
   per rename. The extracted `local_cost` supplies all five local counters.
2. [RustIndex](RustIndex.lean) proves that each index covers exactly the
   declaration names and points to matching records. [RustSlots](RustSlots.lean)
   follows assignments through both indexes and the collection of the
   destination vector. Each source slot contains a candidate and the
   position of the rename that selected it.
3. [RustCompare](RustCompare.lean) proves the callback result for any
   infallible accumulator, retaining map and atom coordinates.
   [Alignment.order](Alignment.lean) gives precisely the pending pairs
   of the summary, including identities and repetitions, even when all
   three inputs have different orders. The full stream fits by the source
   atom count. Rust feeds the [indexed scan](IndexedScan.lean) directly.
4. The [extracted provider](../../src/audit/correspondence/link.rs) skips
   identities and supplies the two UTF-8 lengths for a change.
   `RustAdapter.inputs` discharges the input relation of
   [RustPreflight.refinement](RustPreflight.lean). A saved refusal takes
   precedence. Otherwise the [cost calculation](../../src/audit/correspondence/link/completion.rs)
   terminates with an exact minimum or an overflow that excludes every
   representable budget. `Completion.preflight_iff` connects it to suffix
   existence.

The theorem is conditional on successful preparation. It does not prove
that the Rust passes succeed exactly when the Lean summary exists.
The translation, library models and correspondence between Rust callbacks
and their Lean models remain trusted. The concrete collections, wrapper
wiring, allocation behavior and full linker's diagnostic order are outside
the extraction. The proof makes no claim about real provider availability
or certification policy.

## What an arbitrary client can learn

Start with an accepted piece. Allow any suffix of the three input lists,
even an empty or malformed suffix. Two prefixes give the same Boolean answer
on **every** suffix exactly when their lookup functions and nonempty
external reference sets agree (`Residual.full_abstraction`). With variable
finite ceilings, also retain atom count and the two artifact byte totals
(`Residual.Costs.full_abstraction`). Both results have one-declaration
separators. They concern accepted prefixes. An open fragment can carry
unresolved obligations of its own.

A fresh client named `z` refers to source `x` and candidate `y`. When the
prefix defines `x`, the combined audit answers exactly whether `x` maps
to `y` (`Residual.reader_iff`). Varying `y` reads out one map entry.

### A sharp capacity bound

Fix two disjoint lists of n distinct nonempty names and one empty value per
declaration. Vary only the bijection. All independently passing clients see
the same answers at every budget (`Family.closed`). Now permit the reader
above to query the first k source names, fixed in advance, and any target.
Use one common budget for all maps and queries.

`Capacity.Family.fits_iff` proves that an exact deterministic summary fits
in b bits precisely when **n! / (n-k)! ≤ 2ᵇ**, for 0 ≤ k ≤ n. Every ordered
selection of k targets extends to a permutation. Two selections that differ
are distinguished by a query. Conversely an index into the list of selections
suffices. Enumeration proves existence and can be prohibitively expensive.

With 58 names on each side, **256 bits suffice for 54 queryable names and
fail for 55** (`Family.threshold_256`). The fixture uses ASCII names of
lengths 1 through 58. The client name adds one byte and its reference adds
1 to 58 bytes per artifact. The ceilings are 59 declarations, 59 atoms and
6,846 bytes. The bound counts all information available to the query about
the selected permutation. A digest used to retrieve an external map
has additional state. The theorem makes no cryptographic claim.

The [Rust test](../capacity.rs) recovers each map through both audit paths.
All 120 permutations of five names yield 1, 5, 20, 60, 120 and 120 distinct
answer patterns as k increases from 0 to 5. Two 58-name permutations agree
for the first 54 sources and differ on the next. Lean proves the general
bound without enumerating 58! cases.

## What a partial publication can establish

Each history lists the facts established at the requested revision. Assume
the caller supplies a complete finite family of feasible histories. A
positive policy stays true when more facts are established. Require it to
hold in every feasible history and require at least one feasible history.
An inconsistent observation with no possible history establishes nothing.

| Possible histories | Individually certain steps | A complete route in every history |
| --- | --- | --- |
| Direct, or both extraction and proof | None | Yes |
| All three steps, or none | None | No |

`Histories.Examples.routes` checks this distinction.
`Provenance.exact_iff_feasible` explains why intersecting a nonempty
family can lose information. Instead keep only the inclusion-minimal
histories. None contains another, so they form an antichain.
`Histories.minima_spec` verifies an executable reduction.
`Histories.full_abstraction` proves that two families agree on **all**
positive policies exactly when these antichains match as sets of sets.

Two different operations have different consequences for reuse.

* For independent observations, allow every pair of histories and union
  their facts. `prune_before_product` permits reducing each side first.
  A shared producer failure may invalidate the independence assumption.
* A later receipt can rule out histories. `filter_iff` proves that filtering
  the reduced family works for all inputs exactly when the filter keeps
  every subset of each history it keeps. Suppose extraction is certain and
  proof is uncertain. Reduction keeps extraction alone. A later proof
  receipt selects the discarded history where both ran. Apply that receipt
  to the original family (`Examples.conditioning`).

This model assumes the feasible histories. It cannot infer them from
partial files or establish how a real writer crashed. Even the minimal
family can grow exponentially with independent alternatives.

## Next experiments

1. **Diagnostics as observations.** Can every retained occurrence be the
   first failure in some context? Try satisfying its predecessors with
   the least completion, then redirecting an unchanged reference using a
   fresh name. Repeat under a fixed resource ceiling.
2. **Recoverable publication.** Enumerate interruptions between file
   replacements and compare what a reader knows with and without a trusted
   batch receipt. Include a retry leaving byte-identical records. Identify
   which observation first distinguishes a completed run from stale reuse.
