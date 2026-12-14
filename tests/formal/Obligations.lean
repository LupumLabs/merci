import Composition
import Prefix

/-!
# Coordinated edits with open references

A block groups each proposed map entry with its two declarations. The three
orders need not agree. A block need not pass the audit, even in isolation.
We compare values, kinds, lengths and internal references as soon as possible.
An external source reference gives a pair of names to check later, even
when both names agree. Only closing the last summary may assume that no
more declarations will arrive.

`summarize_append` gives equality before closure. `Plan.partition` proves
agreement with the audit for any grouping and independent permutations
of the three lists. `Plan.batch_compact` allows one-shot resolution after
deduplication and truncation at the first incompatible demand in each leaf.

The observation is the Boolean result of the bundled unbounded model on
complete, resolved encodings. There is no claim about diagnostic order,
resource limits, frontend resolution or execution of Rust code.
-/
namespace Merci.Correspondence.Obligations
open List

/-- A nonempty partition cell with exact coverage on both sides. Duplicates
are permitted as inputs and rejected by checking. -/
structure Block where
  src : Artifact
  tgt : Artifact
  ren : List Rename
  nonempty : src ≠ []
  sources : (ren.map (·.source)).Perm (names src)
  targets : (ren.map (·.target)).Perm (names tgt)

def Block.append (p q : Block) : Block where
  src := p.src ++ q.src
  tgt := p.tgt ++ q.tgt
  ren := p.ren ++ q.ren
  nonempty := by simp [p.nonempty]
  sources := by simpa only [names, map_append] using p.sources.append q.sources
  targets := by simpa only [names, map_append] using p.targets.append q.targets

/-- Once prepared, no declarations or value atoms are kept. A pending
pair records the original reference and the actual candidate reference. -/
structure Summary where
  ren : List Rename
  pending : List Rename
  deriving DecidableEq

private def distinct (m : List Rename) :=
  decide (m.map (·.source)).Nodup && decide (m.map (·.target)).Nodup

private def missing (m : List Rename) (r : Rename) :=
  (lookup m r.source).isNone

private def fits (m : List Rename) (r : Rename) :=
  match lookup m r.source with
  | some t => t == r.target
  | none => true

private def external (m : List Rename) (r : Rename) :=
  r.source == r.target && !decide (r.target ∈ m.map (·.target))

/-- Reject either kind of name collision or a wrong image of a known
source. Retain every occurrence for which no source is yet known. -/
private def resolve (m rs : List Rename) (ok : Bool) : Option Summary :=
  if distinct m && ok && rs.all (fits m) then
    some ⟨m, rs.filter (missing m)⟩
  else none

def link : Option Summary → Option Summary → Option Summary
  | some p, some q => resolve (p.ren ++ q.ren) (p.pending ++ q.pending) true
  | _, _ => none

/-- Close a prepared result. Its remaining references must agree literally
and avoid capture. -/
def close : Option Summary → Bool
  | some p => p.pending.all (external p.ren)
  | none => false

private theorem distinct_append {m n : List Rename} (h : distinct (m ++ n)) :
    distinct m ∧ distinct n := by
  simp only [distinct, Bool.and_eq_true, decide_eq_true_eq, map_append, nodup_append] at *
  exact ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2.1, h.2.2.1⟩⟩

private theorem lookup_stays {m M : List Rename} (nd : distinct M) (inc : m ⊆ M)
    {s t : String} (h : lookup m s = some t) : lookup M s = some t := by
  obtain ⟨r, hr, rfl, rfl⟩ := lookup_eq_some h
  simp only [distinct, Bool.and_eq_true, decide_eq_true_eq] at nd
  exact lookup_of_mem nd.1 (inc hr)

private theorem all_and {α : Type} (xs : List α) (p q : α → Bool) :
    xs.all (fun a => p a && q a) = (xs.all p && xs.all q) := by
  rw [Bool.eq_iff_iff]
  simp only [all_eq_true, Bool.and_eq_true]
  exact ⟨fun h => ⟨fun a ha => (h a ha).1, fun a ha => (h a ha).2⟩,
    fun h a ha => ⟨h.1 a ha, h.2 a ha⟩⟩

/-- A check already made against a smaller map remains valid in any
unambiguous extension. Only its unresolved pairs have to be revisited. -/
private theorem discharge {m M : List Rename} (nd : distinct M) (inc : m ⊆ M)
    (rs : List Rename) :
    rs.all (fits M) = (rs.all (fits m) && (rs.filter (missing m)).all (fits M)) := by
  rw [all_filter, ← all_and]
  apply all_congr rfl
  intro r
  cases h : lookup m r.source with
  | none => simp [missing, fits, h]
  | some t => simp [missing, fits, h, lookup_stays nd inc h]

private theorem residual {m M : List Rename} (nd : distinct M) (inc : m ⊆ M)
    (rs : List Rename) :
    (rs.filter (missing m)).filter (missing M) = rs.filter (missing M) := by
  rw [filter_filter]
  apply congrArg (fun p => rs.filter p)
  funext r
  cases h : lookup m r.source with
  | none => simp [missing, h]
  | some t => simp [missing, lookup_stays nd inc h]

private theorem resolve_append (m n rs ss : List Rename) (x y : Bool) :
    link (resolve m rs x) (resolve n ss y) =
      resolve (m ++ n) (rs ++ ss) (x && y) := by
  by_cases h : distinct (m ++ n) = true
  · obtain ⟨hm, hn⟩ := distinct_append h
    have l := subset_append_left m n
    have r := subset_append_right m n
    simp only [resolve, hm, hn, h, Bool.true_and, all_append, filter_append]
    rw [discharge h l rs, discharge h r ss]
    split <;> split <;>
      simp only [link, resolve, h, Bool.true_and, all_append, filter_append,
        residual h l, residual h r, Bool.and_eq_true] at * <;> grind
  · simp only [resolve, h, Bool.false_eq_true, Bool.and_eq_true, false_and, ↓reduceIte]
    split <;> split <;> simp [link, resolve, h]

/-! ## From declarations to obligations -/

/-- A temporary row in the local check, aligned by name, not position. -/
private abbrev Row := List Atom × Option Declaration

private def row (p : Block) (d : Declaration) : Row :=
  (d.atoms, (lookup p.ren d.name).bind (find p.tgt))

private def rows (p : Block) := p.src.map (row p)

private def shape : Atom × Atom → Bool
  | (.value x, .value y) => x == y
  | (.reference _, .reference _) => true
  | _ => false

private def pair : Atom × Atom → Option Rename
  | (.reference x, .reference y) => some ⟨x, y⟩
  | _ => none

private def aligned : Row → Bool
  | (xs, some c) => xs.length == c.atoms.length && (xs.zip c.atoms).all shape
  | (_, none) => false

private def pairs : Row → List Rename
  | (xs, some c) => (xs.zip c.atoms).filterMap pair
  | (_, none) => []

/-- No successful closed audit is required of a block. -/
def summarize (p : Block) : Option Summary :=
  resolve p.ren ((rows p).flatMap pairs)
    (wellFormed p.src && wellFormed p.tgt && (rows p).all aligned)

private theorem nodup {p : Block} (h : distinct p.ren) :
    (names p.src).Nodup ∧ (names p.tgt).Nodup := by
  simp only [distinct, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨p.sources.nodup_iff.mp h.1, p.targets.nodup_iff.mp h.2⟩

private theorem inside (p : Block) {s : String} (hs : s ∈ names p.src) :
    ∃ r ∈ p.ren, r.source = s :=
  mem_map.mp (p.sources.mem_iff.mpr hs)

private theorem row_stays {p P : Block}
    (small : distinct p.ren) (big : distinct P.ren) (maps : p.ren ⊆ P.ren)
    (decls : p.tgt ⊆ P.tgt) (d : Declaration) (hd : d ∈ p.src) :
    row P d = row p d := by
  obtain ⟨r, hr, hs⟩ := inside p (mem_map.mpr ⟨d, hd, rfl⟩)
  obtain ⟨c, hc, ht⟩ := mem_map.mp (p.targets.mem_iff.mp (mem_map.mpr ⟨r, hr, rfl⟩))
  have nd := (nodup small).2
  have ND := (nodup big).2
  simp only [distinct, Bool.and_eq_true, decide_eq_true_eq] at small big
  simp only [row, ← hs, lookup_of_mem small.1 hr, lookup_of_mem big.1 (maps hr),
    Option.bind_some, ← ht, find_of_mem nd hc, find_of_mem ND (decls hc)]

private theorem rows_append (p q : Block) (h : distinct (p.ren ++ q.ren)) :
    rows (p.append q) = rows p ++ rows q := by
  obtain ⟨hp, hq⟩ := distinct_append h
  unfold rows
  change (p.src ++ q.src).map _ = _
  rw [map_append]
  congr 1
  · exact map_congr_left (row_stays hp h (subset_append_left ..) (subset_append_left ..))
  · exact map_congr_left (row_stays hq h (subset_append_right ..) (subset_append_right ..))

private theorem lengths (p : Block) :
    p.src.length = p.tgt.length ∧ p.src.length = p.ren.length := by
  have hs := p.sources.length_eq
  have ht := p.targets.length_eq
  simp only [names, length_map] at hs ht
  exact ⟨hs.symm.trans ht, hs.symm⟩

private theorem tgt_nonempty (p : Block) : p.tgt ≠ [] := by
  intro e
  exact p.nonempty (length_eq_zero_iff.mp (by rw [(lengths p).1, e, length_nil]))

private theorem wellFormed_append {s t : Artifact} (ns : s ≠ []) (nt : t ≠ [])
    (nd : (names (s ++ t)).Nodup) :
    wellFormed (s ++ t) = (wellFormed s && wellFormed t) := by
  have eq : names (s ++ t) = names s ++ names t := by simp [names]
  obtain ⟨hs, ht, _⟩ := nodup_append.mp (eq ▸ nd : (names s ++ names t).Nodup)
  have ns' : s ++ t ≠ [] := by simp [ns]
  simp only [wellFormed, isEmpty_eq_false_iff.mpr ns, isEmpty_eq_false_iff.mpr nt,
    isEmpty_eq_false_iff.mpr ns', all_append, nd, hs, ht, decide_true,
    Bool.not_false, Bool.true_and, Bool.and_true]

/-- The operational composition law. This is equality of open results,
including failures, the whole map, and the exact remaining pair list. -/
theorem summarize_append (p q : Block) :
    link (summarize p) (summarize q) = summarize (p.append q) := by
  unfold summarize
  rw [resolve_append]
  by_cases h : distinct (p.ren ++ q.ren) = true
  · obtain ⟨hs, ht⟩ := nodup (p := p.append q) h
    rw [rows_append p q h, flatMap_append, all_append]
    simp only [Block.append, wellFormed_append p.nonempty q.nonempty hs,
      wellFormed_append (tgt_nonempty p) (tgt_nonempty q) ht]
    congr 1
    grind
  · simp [resolve, Block.append, h]

/-! ## Closing against the bundled audit -/

private def satisfied (m : List Rename) (r : Rename) :=
  fits m r && (!missing m r || external m r)

private theorem close_resolve (m rs : List Rename) (ok : Bool) :
    close (resolve m rs ok) = (distinct m && ok && rs.all (satisfied m)) := by
  unfold resolve satisfied
  rw [all_and, ← all_filter]
  split <;> simp only [close, Bool.and_eq_true] at * <;> grind

private theorem lookup_missing (p : Block) {s : String} (hs : s ∉ names p.src) :
    lookup p.ren s = none := by
  cases h : lookup p.ren s with
  | none => rfl
  | some t =>
    obtain ⟨r, hr, rfl, _⟩ := lookup_eq_some h
    exact False.elim (hs (p.sources.mem_iff.mp (mem_map.mpr ⟨r, hr, rfl⟩)))

private theorem missing_iff (p : Block) (nd : distinct p.ren) (r : Rename) :
    missing p.ren r ↔ r.source ∉ names p.src := by
  by_cases hs : r.source ∈ names p.src
  · obtain ⟨e, he, en⟩ := inside p hs
    simp only [distinct, Bool.and_eq_true, decide_eq_true_eq] at nd
    rw [← en] at hs
    simp [missing, hs, ← en, lookup_of_mem nd.1 he]
  · simp [missing, hs, lookup_missing p hs]

private theorem pair_iff (a : Atom × Atom) (r : Rename) :
    pair a = some r ↔ a = (.reference r.source, .reference r.target) := by
  obtain ⟨x, y⟩ := a
  cases r
  cases x <;> cases y <;> simp [pair]

private theorem pairs_iff (p : Block) (d : Declaration) (r : Rename) :
    r ∈ pairs (row p d) ↔ ∃ c, (lookup p.ren d.name).bind (find p.tgt) = some c ∧
      (.reference r.source, .reference r.target) ∈ d.atoms.zip c.atoms := by
  unfold row
  cases (lookup p.ren d.name).bind (find p.tgt) <;> simp [pairs, mem_filterMap, pair_iff]

/-- Exact contents of a successful summary. This includes unchanged pairs
and references to names that occur locally only on the candidate side. -/
theorem summary_spec {p : Block} {s : Summary} (h : summarize p = some s) :
    s.ren = p.ren ∧ ∀ r, r ∈ s.pending ↔
      r.source ∉ names p.src ∧ ∃ d ∈ p.src, ∃ c,
        (lookup p.ren d.name).bind (find p.tgt) = some c ∧
          (.reference r.source, .reference r.target) ∈ d.atoms.zip c.atoms := by
  unfold summarize resolve at h
  split at h
  · rename_i ok
    cases h
    simp only [Bool.and_eq_true] at ok
    refine ⟨rfl, fun r => ?_⟩
    simp only [mem_filter, missing_iff p ok.1.1, rows, flatMap_map, mem_flatMap, pairs_iff]
    exact and_comm
  · contradiction

/-- Successful preparation checks every resolved arity and filters the
reference pairs in source order, retaining repeated occurrences. -/
theorem summary_rows {p : Block} {s : Summary} (h : summarize p = some s) :
    (∀ d ∈ p.src, ∀ c, (lookup p.ren d.name).bind (find p.tgt) = some c →
      d.atoms.length = c.atoms.length) ∧
    s.pending = (p.src.flatMap fun d =>
      ((lookup p.ren d.name).bind (find p.tgt)).elim [] fun c =>
        (d.atoms.zip c.atoms).filterMap fun
          | (.reference x, .reference y) => some (⟨x, y⟩ : Rename)
          | _ => none).filter fun r => (lookup p.ren r.source).isNone := by
  unfold summarize resolve at h
  split at h
  · rename_i ok
    cases h
    simp only [Bool.and_eq_true, rows, all_map, all_eq_true] at ok
    constructor
    · intro d hd c hc
      have body := ok.1.2.2 d hd
      simp only [Function.comp_apply, row, hc, aligned, Bool.and_eq_true, beq_iff_eq] at body
      exact body.1
    · simp only [rows, flatMap_map]
      congr 2
      funext d
      unfold row
      cases (lookup p.ren d.name).bind (find p.tgt) <;> rfl
  · contradiction

/-- Successful preparation already establishes uniqueness of local endpoints. -/
theorem summary_nodup {p : Block} {s : Summary} (h : summarize p = some s) :
    (s.ren.map Rename.source).Nodup ∧ (s.ren.map Rename.target).Nodup := by
  unfold summarize resolve at h
  split at h
  · rename_i ok
    cases h
    simp only [distinct, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ok.1.1
  · contradiction

/-- An empty suffix has no declarations and generates no new demands. -/
theorem link_empty (p : Block) :
    link (summarize p) (some ⟨[], []⟩) = summarize p := by
  change link (summarize p) (resolve [] [] true) = summarize p
  rw [summarize, resolve_append, append_nil, append_nil, Bool.and_true]

private theorem reference (p : Block) (nd : distinct p.ren) (x y : String) :
    corresponds (names p.src) (names p.tgt) p.ren (.reference x) (.reference y) =
      satisfied p.ren ⟨x, y⟩ := by
  by_cases hx : x ∈ names p.src
  · obtain ⟨r, hr, rfl⟩ := inside p hx
    simp only [distinct, Bool.and_eq_true, decide_eq_true_eq] at nd
    simp [corresponds, hx, satisfied, fits, missing, lookup_of_mem nd.1 hr]
  · have target : y ∈ p.ren.map (·.target) ↔ y ∈ names p.tgt := p.targets.mem_iff
    simp [corresponds, hx, satisfied, fits, missing, lookup_missing p hx, external, target]

private def auditRow (p : Block) : Row → Bool
  | (xs, some c) =>
    xs.length == c.atoms.length && (xs.zip c.atoms).all fun (a, b) =>
      corresponds (names p.src) (names p.tgt) p.ren a b
  | (_, none) => false

private theorem audit_row (p : Block) (nd : distinct p.ren) (r : Row) :
    auditRow p r = (aligned r && (pairs r).all (satisfied p.ren)) := by
  rcases r with ⟨xs, _ | c⟩
  · rfl
  simp only [auditRow, aligned, pairs, Bool.and_assoc, all_filterMap, ← all_and]
  apply congrArg (fun b => xs.length == c.atoms.length && b)
  apply all_congr rfl
  rintro ⟨a, b⟩
  cases a <;> cases b <;> simp only [shape, pair, Bool.and_true, Bool.true_and] <;>
    first | rfl | exact reference p nd _ _

private theorem audit_bodies (p : Block) (nd : distinct p.ren) :
    bodiesCorrespond p.src p.tgt p.ren =
      ((rows p).all aligned && ((rows p).flatMap pairs).all (satisfied p.ren)) := by
  have h : bodiesCorrespond p.src p.tgt p.ren = (rows p).all (auditRow p) := by
    rw [rows, all_map, bodiesCorrespond]
    apply all_congr rfl
    intro d
    simp only [Function.comp_apply, row]
    cases (lookup p.ren d.name).bind (find p.tgt) <;> rfl
  rw [h, all_flatMap, ← all_and]
  exact all_congr rfl (audit_row p nd)

private theorem nonempty_name {a : Artifact} (h : wellFormed a) {s : String}
    (hs : s ∈ names a) : s.isEmpty = false := by
  obtain ⟨d, hd, rfl⟩ := mem_map.mp hs
  simp only [wellFormed, Bool.and_eq_true, all_eq_true, Bool.not_eq_true'] at h
  exact (h.1.2 d hd).1

/-- The structural clauses of the audit simplify under endpoint coverage,
including the cases of empty names and repeated declarations. -/
private theorem audit_structure (p : Block) :
    audit p.src p.tgt p.ren =
      (distinct p.ren && (wellFormed p.src && wellFormed p.tgt) &&
        bodiesCorrespond p.src p.tgt p.ren) := by
  rw [Bool.eq_iff_iff]
  simp only [audit, distinct, Bool.and_eq_true, beq_iff_eq, all_eq_true,
    decide_eq_true_eq, Bool.not_eq_true']
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨hs, ht⟩, _⟩, _⟩, _⟩, ds⟩, dt⟩, b⟩
    exact ⟨⟨⟨ds, dt⟩, hs, ht⟩, b⟩
  · rintro ⟨⟨⟨ds, dt⟩, hs, ht⟩, b⟩
    refine ⟨⟨⟨⟨⟨⟨⟨hs, ht⟩, (lengths p).1⟩, (lengths p).2⟩, ?_⟩, ds⟩, dt⟩, b⟩
    intro r hr
    have s := p.sources.mem_iff.mp (mem_map.mpr ⟨r, hr, rfl⟩)
    have t := p.targets.mem_iff.mp (mem_map.mpr ⟨r, hr, rfl⟩)
    exact ⟨⟨⟨nonempty_name hs s, nonempty_name ht t⟩, s⟩, t⟩

/-- Closing one block is exactly the unbounded audit. -/
theorem close_summarize (p : Block) :
    close (summarize p) = audit p.src p.tgt p.ren := by
  rw [summarize, close_resolve, audit_structure]
  by_cases h : distinct p.ren = true
  · rw [audit_bodies p h]
    simp only [Bool.and_assoc]
  · simp [h]

/-! ## Arbitrary nonempty partitions and parenthesizations -/

/-- A finite nonempty family of blocks with a chosen grouping. -/
inductive Plan where
  | leaf (block : Block)
  | join (left right : Plan)

namespace Plan

/-- The full input, used only to state what the result should be. -/
def whole : Plan → Block
  | .leaf p => p
  | .join l r => l.whole.append r.whole

/-- Check each leaf just once, passing only summaries to the parent. -/
def prepare : Plan → Option Summary
  | .leaf p => summarize p
  | .join l r => link l.prepare r.prepare

/-- The open result is independent of where the cuts were made and the
order of combining adjacent pieces. In particular, a failed subtree
cannot be rescued by any later link. -/
theorem prepare_eq (t : Plan) : t.prepare = summarize t.whole := by
  induction t with
  | leaf => rfl
  | join l r il ir => rw [prepare, il, ir, summarize_append, whole]

theorem close_eq (t : Plan) :
    close t.prepare = audit t.whole.src t.whole.tgt t.whole.ren := by
  rw [prepare_eq, close_summarize]

end Plan

private theorem formed_perm {s t : Artifact} (h : s.Perm t) :
    wellFormed s = wellFormed t := by
  have nonempty : s ≠ [] ↔ t ≠ [] := by
    constructor
    · intro hs ht
      exact hs (h.trans (ht ▸ Perm.refl t)).eq_nil
    · intro ht hs
      exact ht (h.symm.trans (hs ▸ Perm.refl s)).eq_nil
  rw [Bool.eq_iff_iff]
  simp only [wellFormed, Bool.and_eq_true, Bool.not_eq_true', isEmpty_eq_false_iff,
    decide_eq_true_eq, names, nonempty, (h.map (·.name)).nodup_iff, h.all_eq]

private theorem distinct_perm {m n : List Rename} (h : m.Perm n) :
    distinct m = distinct n := by
  rw [Bool.eq_iff_iff]
  simp only [distinct, Bool.and_eq_true, decide_eq_true_eq,
    (h.map (·.source)).nodup_iff, (h.map (·.target)).nodup_iff]

private theorem satisfied_perm {m n : List Rename} (h : m.Perm n) (hm : distinct m)
    (hn : distinct n) : satisfied m = satisfied n := by
  funext r
  have eq : lookup m r.source = lookup n r.source := by
    cases a : lookup m r.source with
    | some t => exact (lookup_stays hn h.subset a).symm
    | none =>
      cases b : lookup n r.source with
      | none => rfl
      | some t => exact a.symm.trans (lookup_stays hm h.symm.subset b)
  simp only [satisfied, fits, missing, external, eq, (h.map (·.target)).mem_iff]

private theorem reorder (p q : Block) (s : p.src.Perm q.src) (t : p.tgt.Perm q.tgt)
    (m : p.ren.Perm q.ren) :
    audit p.src p.tgt p.ren = audit q.src q.tgt q.ren := by
  rw [audit_structure, audit_structure, formed_perm s, formed_perm t, distinct_perm m]
  by_cases hq : distinct q.ren = true
  · have hp : distinct p.ren := (distinct_perm m).trans hq
    have perm : (rows p).Perm (rows q) := by
      unfold rows
      rw [map_congr_left (fun d hd => (row_stays hp hq m.subset t.subset d hd).symm)]
      exact s.map _
    rw [audit_bodies p hp, audit_bodies q hq, satisfied_perm m hp hq, perm.all_eq,
      (perm.flatMap_right pairs).all_eq]
  · simp [hq]

/-- Exactness for any partition and any grouping, even if the original
list orders are interleaved across blocks. Source declarations, candidate
declarations and map entries may each be permuted independently. -/
theorem Plan.partition (p : Plan) {src tgt : Artifact} {ren : List Rename}
    (s : p.whole.src.Perm src) (t : p.whole.tgt.Perm tgt) (m : p.whole.ren.Perm ren) :
    close p.prepare = audit src tgt ren := by
  let q : Block := {
    src, tgt, ren
    nonempty := by
      intro empty
      exact p.whole.nonempty (s.trans (empty ▸ Perm.refl src)).eq_nil
    sources := (m.symm.map _).trans (p.whole.sources.trans (s.map _))
    targets := (m.symm.map _).trans (p.whole.targets.trans (t.map _)) }
  exact p.close_eq.trans (reorder p.whole q s t m)

/-! ## Discharging all leaves in one batch -/

private def entries (p : Option Summary) := p.elim [] Summary.ren
private def obligations (p : Option Summary) := p.elim [] Summary.pending

/-- Concatenate all available maps and pending pairs before resolving
anything. A failure in any input is final. -/
private def collect (xs : List (Option Summary)) :=
  resolve (xs.flatMap entries) (xs.flatMap obligations) (xs.all Option.isSome)

/-- The closed one-shot check, rejecting the empty batch. -/
def batch (xs : List (Option Summary)) : Bool :=
  !xs.isEmpty && close (collect xs)

private theorem collect_append (xs ys : List (Option Summary)) :
    collect (xs ++ ys) = link (collect xs) (collect ys) := by
  simp only [collect, flatMap_append, all_append, resolve_append]

private theorem collect_resolved (m rs : List Rename) (ok : Bool) :
    collect [resolve m rs ok] = resolve m rs ok := by
  have singleton (x : Option Summary) :
      collect [x] = link x (resolve [] [] true) := by cases x <;> rfl
  rw [singleton, resolve_append, append_nil, append_nil, Bool.and_true]

def Plan.leaves : Plan → List Block
  | .leaf p => [p]
  | .join l r => l.leaves ++ r.leaves

private theorem leaves_nonempty (t : Plan) : t.leaves ≠ [] := by
  induction t with
  | leaf => simp [Plan.leaves]
  | join l r il _ => simp [Plan.leaves, il]

private theorem collect_leaves (t : Plan) :
    collect (t.leaves.map summarize) = t.prepare := by
  induction t with
  | leaf p => exact collect_resolved _ _ _
  | join l r il ir =>
    rw [Plan.leaves, map_append, collect_append, il, ir, Plan.prepare]

/-- Regrouping a fixed sequence of leaves preserves even the order and
multiplicity of the residual pairs. -/
theorem Plan.regroup {p q : Plan} (same : p.leaves = q.leaves) :
    p.prepare = q.prepare := by
  rw [← collect_leaves, ← collect_leaves q, same]

/-- Resolving all pending references at once agrees with resolving them
incrementally, for any grouping of the same leaves. -/
theorem Plan.batch_eq (t : Plan) :
    batch (t.leaves.map summarize) = close t.prepare := by
  rw [batch, isEmpty_map, isEmpty_eq_false_iff.mpr (leaves_nonempty t),
    Bool.not_false, Bool.true_and, collect_leaves]

/-- Transform the pending list of each successful local check. -/
def repack (f : List Rename → List Rename) : Option Summary → Option Summary :=
  Option.map fun p => { p with pending := f p.pending }

private theorem satisfied_eq {m : List Rename} (nd : distinct m) :
    satisfied m = Prefix.accepts m := by
  funext r
  by_cases h : r.source ∈ m.map Rename.source
  · obtain ⟨e, he, eq⟩ := mem_map.mp h
    have unique := of_decide_eq_true (Bool.and_eq_true_iff.mp nd).1
    have known : lookup m r.source = some e.target := eq ▸ lookup_of_mem unique he
    simp [Prefix.accepts, corresponds, satisfied, fits, missing, known, h]
  · have unknown : lookup m r.source = none := by
      cases l : lookup m r.source with
      | none => rfl
      | some y =>
        obtain ⟨e, he, eq, _⟩ := lookup_eq_some l
        exact False.elim (h (mem_map.mpr ⟨e, he, eq⟩))
    simp [Prefix.accepts, corresponds, satisfied, fits, missing, external, unknown, h]

/-- Closing two summaries checks both sets of demands against the full map. -/
theorem close_link_iff (s t : Summary) :
    close (link (some s) (some t)) = true ↔
      ((s.ren ++ t.ren).map Rename.source).Nodup ∧
      ((s.ren ++ t.ren).map Rename.target).Nodup ∧
      ∀ r ∈ s.pending ++ t.pending, Prefix.accepts (s.ren ++ t.ren) r = true := by
  rw [link, close_resolve]
  by_cases nd : distinct (s.ren ++ t.ren) = true
  · rw [satisfied_eq nd]
    simp only [distinct, Bool.and_eq_true, decide_eq_true_eq, all_eq_true, and_true, and_assoc]
  · simp only [distinct, Bool.and_eq_true, decide_eq_true_eq, and_true, ← and_assoc] at nd ⊢
    exact iff_of_false (fun h => nd h.1) (fun h => nd h.1)

private theorem compact_all {m : List Rename} (nd : distinct m) (rs : List Rename) :
    (Prefix.compact id rs).all (satisfied m) = rs.all (satisfied m) := by
  have noFailure (xs : List Rename) :
      xs.all (Prefix.accepts m) ↔ Prefix.firstBad id (Prefix.accepts m) xs = none := by
    simp [all_eq_true, Prefix.firstBad, find?_eq_none]
  have targets := of_decide_eq_true (Bool.and_eq_true_iff.mp nd).2
  rw [satisfied_eq nd, Bool.eq_iff_iff, noFailure, noFailure, Prefix.first_refusal id targets]

/-- A collision between endpoint names rejects the batch before any pending
reference is considered. Otherwise the combined map is a partial injection. -/
theorem batch_compact (xs : List (Option Summary)) :
    batch (xs.map (repack (Prefix.compact id))) = batch xs := by
  let f := Prefix.compact (α := Rename) id
  have ren (p : Option Summary) : entries (repack f p) = entries p := by cases p <;> rfl
  have ok (p : Option Summary) : (repack f p).isSome = p.isSome := by cases p <;> rfl
  change batch (xs.map (repack f)) = batch xs
  simp only [batch, collect, close_resolve, isEmpty_map, flatMap_map, ren,
    all_map, Function.comp_def, ok, all_flatMap]
  by_cases nd : distinct (xs.flatMap entries) = true
  · have same (p : Option Summary) :
        (obligations (repack f p)).all (satisfied (xs.flatMap entries)) =
          (obligations p).all (satisfied (xs.flatMap entries)) := by
      cases p with
      | none => rfl
      | some p => exact compact_all nd p.pending
    simp only [same]
  · simp [nd]

/-- One batch after compacting each leaf agrees with the original audit. -/
theorem Plan.batch_compact (p : Plan) {src tgt : Artifact} {ren : List Rename}
    (s : p.whole.src.Perm src) (t : p.whole.tgt.Perm tgt) (m : p.whole.ren.Perm ren) :
    batch ((p.leaves.map summarize).map (repack (Prefix.compact id))) = audit src tgt ren := by
  rw [Obligations.batch_compact, p.batch_eq, p.partition s t m]

/-! ## Coordinated and unchanged clients -/

namespace Examples

private def one (s t : String) (xs ys : List Atom) : Block :=
  ⟨[⟨s, xs⟩], [⟨t, ys⟩], [⟨s, t⟩], by simp, .refl _, .refl _⟩

private def client (x y : String) :=
  one "client" "client" [.reference x] [.reference y]

private def provider (x y : String) :=
  one x y [.value "v"] [.value "v"]

private def triple : Artifact :=
  [⟨"a", [.value "v"]⟩, ⟨"b", [.value "v"]⟩, ⟨"c", [.value "v"]⟩]

private def first : Block :=
  ⟨triple, triple, [⟨"a", "b"⟩, ⟨"b", "c"⟩, ⟨"c", "a"⟩], by decide, by decide, by decide⟩

private def second : Block :=
  ⟨triple, triple, [⟨"a", "c"⟩, ⟨"b", "a"⟩, ⟨"c", "b"⟩], by decide, by decide, by decide⟩

/-- The two cycles from OpenContext. The changed client fails alone
and can distinguish their maps after linking. -/
theorem coordinated :
    summarize (client "a" "b") = some ⟨[⟨"client", "client"⟩], [⟨"a", "b"⟩]⟩ ∧
    close (summarize (client "a" "b")) = false ∧
    batch [summarize first, summarize (client "a" "b")] = true ∧
    batch [summarize second, summarize (client "a" "b")] = false := by decide

/-- Both unchanged pairs matter. One becomes stale when its source is
bound. The other remains external and is captured at closure. -/
theorem unchanged :
    summarize (client "old" "old") = some ⟨[⟨"client", "client"⟩], [⟨"old", "old"⟩]⟩ ∧
    link (summarize (client "old" "old")) (summarize (provider "old" "new")) = none ∧
    link (summarize (client "new" "new")) (summarize (provider "old" "new")) =
      some ⟨[⟨"client", "client"⟩, ⟨"old", "new"⟩], [⟨"new", "new"⟩]⟩ ∧
    batch [summarize (client "new" "new"), summarize (provider "old" "new")] = false := by
  decide

private def left : Block :=
  one "x" "x1" [.reference "y", .reference "y"] [.reference "y1", .reference "y1"]

private def right : Block :=
  one "y" "y1" [.reference "x"] [.reference "x1"]

/-- Each fragment needs the other. The repeated obligation can be
discharged once, and neither fragment can be audited in isolation. -/
theorem mutual_edits :
    close (summarize left) = false ∧ close (summarize right) = false ∧
    repack (Prefix.compact id) (summarize left) = some ⟨[⟨"x", "x1"⟩], [⟨"y", "y1"⟩]⟩ ∧
    batch ([summarize left, summarize right].map (repack (Prefix.compact id))) = true := by
  decide

end Examples
end Merci.Correspondence.Obligations

#print axioms Merci.Correspondence.Obligations.summary_spec
#print axioms Merci.Correspondence.Obligations.summary_rows
#print axioms Merci.Correspondence.Obligations.summary_nodup
#print axioms Merci.Correspondence.Obligations.link_empty
#print axioms Merci.Correspondence.Obligations.close_link_iff
#print axioms Merci.Correspondence.Obligations.summarize_append
#print axioms Merci.Correspondence.Obligations.close_summarize
#print axioms Merci.Correspondence.Obligations.Plan.prepare_eq
#print axioms Merci.Correspondence.Obligations.Plan.regroup
#print axioms Merci.Correspondence.Obligations.Plan.partition
#print axioms Merci.Correspondence.Obligations.Plan.batch_compact
#print axioms Merci.Correspondence.Obligations.Examples.coordinated
#print axioms Merci.Correspondence.Obligations.Examples.unchanged
#print axioms Merci.Correspondence.Obligations.Examples.mutual_edits
