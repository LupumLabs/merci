import CheckedCost
import CompletionBounds
import IndexedScan

/-!
# Completion on machine words

The input relation describes the five local counters and what the projection
returns for each retained reference. The extracted loop must terminate, and
its one cached answer must work for every subsequent query.
-/
namespace Merci.Correspondence.RustPreflight
open Aeneas Aeneas.Std Result MerciCapture.audit.correspondence.link.completion
open Obligations
open Bounded (Limits atoms bytes mapBytes boundedAudit)

variable {T S F : Type}

abbrev Projector (F T : Type) := core.ops.function.Fn F T (Option (Std.Usize × Std.Usize))

/-- An unchanged reference adds no provider. A changed reference charges
both spellings by UTF-8 byte length. -/
def Projects (f : Projector F T) (env : F) (x : T) (r : Rename) : Prop :=
  if r.source = r.target then f.call env x = ok none
  else ∃ a b, f.call env x = ok (some (a, b)) ∧
    a.val = r.source.utf8ByteSize ∧ b.val = r.target.utf8ByteSize

def Local (c : Cost) (p : Block) : Prop :=
  c.declarations.val = p.src.length ∧ c.atoms.val = atoms p.src ∧
  c.source.val = bytes p.src ∧ c.target.val = bytes p.tgt ∧ c.map.val = mapBytes p.ren

def total (c : Cost) (rs : List Rename) : Limits :=
  let m := rs.filter fun r => r.source != r.target
  ⟨c.declarations.val + m.length, c.atoms.val + m.length,
    max (max (c.source.val + Completion.endpointBytes m Rename.source)
      (c.target.val + Completion.endpointBytes m Rename.target)) (c.map.val + mapBytes m)⟩

/-- A structural stop is separate from an unrepresentable minimum. -/
def Exact (l : Limits) : Completion S → Prop
  | .Requires d a b => d.val = l.declarations ∧ a.val = l.atoms ∧ b.val = l.bytes
  | .Overflow => Std.Usize.max < l.declarations ∨ Std.Usize.max < l.atoms ∨ Std.Usize.max < l.bytes
  | .Blocked _ => False

private theorem maximum (x y : Std.Usize) :
    ∃ z, core.cmp.max core.cmp.OrdUsize x y = ok z ∧ z.val = max x.val y.val := by
  refine ⟨if x < y then y else x, rfl, ?_⟩
  simp only [UScalar.lt_equiv]
  split <;> omega

private theorem advance (c : Cost) (r : Rename) (rs : List Rename)
    (change : r.source ≠ r.target) (a b : Std.Usize)
    (ha : a.val = r.source.utf8ByteSize) (hb : b.val = r.target.utf8ByteSize) :
    ∃ next, c.with_provider a b = ok next ∧
      match next with
      | none => Exact (total c (r :: rs)) (Completion.Overflow (S := S))
      | some d => total d rs = total c (r :: rs) := by
  obtain ⟨next, call, cost⟩ := charge_spec c a b
  refine ⟨next, call, ?_⟩
  have differs : (r.source != r.target) = true := bne_iff_ne.mpr change
  cases next with
  | none =>
    simp only [total, Exact, List.filter_cons, differs, ↓reduceIte,
      List.length_cons, Completion.endpointBytes, mapBytes, List.map_cons, List.sum_cons]
    dsimp only at cost
    omega
  | some d =>
    obtain ⟨hd, ht, hs, hg, hm⟩ := cost
    simp only [total, List.filter_cons, differs, ↓reduceIte, List.length_cons,
      Completion.endpointBytes, mapBytes, List.map_cons, List.sum_cons, hd, ht, hs, hg, hm, ha, hb]
    simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private theorem loop_spec (S : Type) (f : Projector F T) (env : F) (xs : Slice T)
    (i : Nat) (c : Cost) (rs : List Rename)
    (rows : List.Forall₂ (Projects f env) (xs.val.drop i) rs) :
    ∃ cache, minimum_loop S f ⟨xs, i⟩ c env = ok cache ∧ Exact (total c rs) cache := by
  induction rs generalizing i c with
  | nil =>
    have past := List.drop_eq_nil_iff.mp (List.forall₂_nil_right_iff.mp rows)
    have done : core.slice.iter.IteratorSliceIter.next ⟨xs, i⟩ = ok (none, ⟨xs, i⟩) := by
      simp [core.slice.iter.IteratorSliceIter.next, show ¬i < xs.val.length from by omega]
    obtain ⟨x, hx, vx⟩ := maximum c.source c.target
    obtain ⟨b, hb, vb⟩ := maximum x c.map
    refine ⟨.Requires c.declarations c.atoms b, ?_, ?_⟩
    · unfold minimum_loop
      rw [loop.eq_def]
      simp! only [minimum_loop.body, done, bind_tc_ok, hx, hb]
    · simp [Exact, total, Completion.endpointBytes, mapBytes, vb, vx]
  | cons r rs ih =>
    have hi : i < xs.val.length := by
      by_contra! past
      rw [List.drop_eq_nil_of_le past, List.forall₂_nil_left_iff] at rows
      contradiction
    rw [List.drop_eq_getElem_cons hi] at rows
    cases rows with
    | cons head tail =>
      have next : core.slice.iter.IteratorSliceIter.next ⟨xs, i⟩ =
          ok (some xs.val[i], ⟨xs, i + 1⟩) := by
        simp [core.slice.iter.IteratorSliceIter.next, hi]
        rfl
      unfold minimum_loop
      rw [loop.eq_def]
      simp! only [minimum_loop.body, next, bind_tc_ok]
      unfold Projects at head
      split at head
      · rename_i same
        simp! only [head, bind_tc_ok]
        have skip : total c (r :: rs) = total c rs := by simp [total, same]
        rw [skip]
        exact ih _ c tail
      · rename_i change
        obtain ⟨a, b, call, ha, hb⟩ := head
        obtain ⟨step, charged, spec⟩ := advance (S := S) c r rs change a b ha hb
        simp! only [call, bind_tc_ok, charged]
        cases step with
        | none => exact ⟨.Overflow, rfl, spec⟩
        | some d =>
          change total d rs = total c (r :: rs) at spec
          rw [← spec]
          exact ih _ d tail

/-- The captured fold terminates. Its first priority is the saved site.
Otherwise, it caches the exact minimum or reports a genuine overflow. -/
theorem minimum_spec (f : Projector F T) (env : F) (xs : Slice T) (c : Cost)
    (blocked : Option S) (rs : List Rename) (rows : List.Forall₂ (Projects f env) xs.val rs) :
    ∃ cache, minimum f c xs blocked env = ok cache ∧
      match blocked with
      | some site => cache = .Blocked site
      | none => Exact (total c rs) cache := by
  cases blocked with
  | some site => exact ⟨.Blocked site, rfl, rfl⟩
  | none => exact loop_spec S f env xs 0 c rs rows

private theorem word_bound (x : Std.Usize) : x.val ≤ Std.Usize.max := by
  rw [← UScalar.max_USize_eq, UScalar.max]
  have := x.hBounds
  omega

private theorem fits_spec {l : Limits} {cache : Completion S} (correct : Exact l cache)
    (d a b : Std.Usize) :
    fits cache d a b = ok (decide (l.declarations ≤ d.val ∧ l.atoms ≤ a.val ∧ l.bytes ≤ b.val)) := by
  cases cache with
  | Blocked _ => contradiction
  | Overflow =>
    have hd := word_bound d
    have ha := word_bound a
    have hb := word_bound b
    simp only [Exact] at correct
    have no : ¬(l.declarations ≤ d.val ∧ l.atoms ≤ a.val ∧ l.bytes ≤ b.val) := by omega
    simp [fits, no]
  | Requires x y z =>
    obtain ⟨hd, ha, hb⟩ := correct
    simp only [fits, ← hd, ← ha, ← hb, UScalar.le_equiv]
    split_ifs <;> simp_all

private theorem projected_rows (f : Projector F T) (env : F) (pair : T → Rename)
    (xs : List T) (project : ∀ x ∈ xs, Projects f env x (pair x)) :
    List.Forall₂ (Projects f env) xs (xs.map pair) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨head, tail⟩ := List.forall_mem_cons.mp project
    exact .cons head (ih tail)

/-- From the ordered external occurrences, the indexed scan produces a
representable slice. The extracted code returns one cache that decides
bounded completion for every subsequent word-sized query. -/
theorem refinement {p : Block} {s : Summary} (prepared : summarize p = some s)
    (c : Cost) (localCost : Local c p)
    (xs : Slice T) (pair : T → Rename) (site : T → S) (order : xs.val.map pair = s.pending)
    (localTarget : String → Bool) (covers : ∀ y, localTarget y = true ↔ y ∈ names p.tgt)
    (f : Projector F T) (env : F) (project : ∀ x ∈ xs.val, Projects f env x (pair x)) :
    let plan := (xs.val.foldl (IndexedScan.step pair localTarget) {}).plan
    ∃ (bound : plan.kept.length ≤ Std.Usize.max) (cache : Completion S),
      minimum f c ⟨plan.kept, bound⟩ (plan.stop.map site) env = ok cache ∧
      ∀ d a b : Std.Usize, ∃ answer, fits cache d a b = ok answer ∧
        (answer = true ↔ ∃ (src tgt : Artifact) (ren : List Rename),
          boundedAudit (p.src ++ src) (p.tgt ++ tgt) (p.ren ++ ren) ⟨d.val, a.val, b.val⟩ = true) := by
  intro plan
  obtain ⟨sub, kept, stop⟩ := IndexedScan.project pair prepared localTarget covers xs.val order
  have bound := sub.length_le.trans xs.property
  have rows := projected_rows f env pair plan.kept fun x hx => project x (sub.subset hx)
  rw [kept] at rows
  obtain ⟨cache, computed, spec⟩ :=
    minimum_spec f env ⟨plan.kept, bound⟩ c (plan.stop.map site) _ rows
  refine ⟨bound, cache, computed, fun d a b =>
    ⟨Completion.canComplete p s ⟨d.val, a.val, b.val⟩, ?_, Completion.preflight_iff prepared _⟩⟩
  simp only [Completion.canComplete, ← stop]
  cases h : plan.stop with
  | some x =>
    simp only [h, Option.map_some] at spec
    rw [spec]
    rfl
  | none =>
    simp only [h, Option.map_none] at spec
    obtain ⟨hd, ha, hs, ht, hm⟩ := localCost
    simpa only [total, hd, ha, hs, ht, hm, Option.map_none, Option.isNone_none,
      Bool.true_and] using fits_spec spec d a b

end Merci.Correspondence.RustPreflight

#print axioms Merci.Correspondence.RustPreflight.minimum_spec
#print axioms Merci.Correspondence.RustPreflight.refinement
