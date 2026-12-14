import RustCompare
import RustSlots
import RustPreflight

/-!
# From successful alignment passes to one cache for all budgets

The declarations and renames are borrowed UTF-8 records. Run the extracted
passes with lookup models for the collection callbacks. The indexed scan
receives references directly, without materializing the external stream.
-/
namespace Merci.Correspondence.RustAdapter
open Aeneas Aeneas.Std Result Obligations
open RustRecords RustText RustFold RustCharges RustIndex RustSlots RustCompare RustPreflight
open MerciCapture.audit.correspondence hiding Atom Declaration Rename
open MerciCapture.audit.correspondence.link (provider local_cost)
open MerciCapture.audit.correspondence.link.completion (minimum fits Cost Completion)

structure Records (p : Block) where
  src : Slice RustDecl
  tgt : Slice RustDecl
  ren : Slice RustRename
  source : src.val.map decl = p.src
  target : tgt.val.map decl = p.tgt
  renames : ren.val.map rename = p.ren
  validSrc : ∀ d ∈ src.val, ValidDecl d
  validTgt : ∀ d ∈ tgt.val, ValidDecl d
  validRen : ∀ r ∈ ren.val, ValidRename r

variable {p : Block} {s : Summary}

def retain (right : Index) := IndexedScan.step pair (fun y => (right y).isSome)

/-- Successful executions, including the collection of all destination slots.
No invariant about the resulting indexes, costs or references is assumed. -/
structure Passes (r : Records p) where
  atoms : Std.Usize
  bytes : Std.Usize
  left : Index
  right : Index
  original : traversal.Totals
  candidate : traversal.Totals
  mapBytes : Std.Usize
  slots : Slots
  dst : Slice Destination
  scan : IndexedScan.State Reference
  source : traversal.declarations insertFn r.src .Source atoms bytes RustIndex.empty =
    ok (.Ok (original, left))
  target : traversal.declarations insertFn r.tgt .Target atoms bytes RustIndex.empty =
    ok (.Ok (candidate, right))
  mapping : traversal.mappings (assignFn left right r.tgt.val) r.ren bytes {} =
    ok (.Ok (mapBytes, slots))
  packed : collect r.src.val.length slots = some dst.val
  compared : traversal.compare (callback (retain right)) imageFn r.src dst (image left dst.val)
    {} = ok (.Ok scan)

/-- A mathematical trace, never allocated by the production callback. -/
def Passes.refs {r : Records p} (t : Passes r) : List Reference :=
  occurrences (image t.left t.dst.val) r.src t.dst

private theorem indexed_pass {ds : List RustDecl} {m : Index}
    (run : Runs (insertStep insertFn) 0 ds RustIndex.empty m) : Indexed ds m := by
  apply indexed _ run
  intro a i d b step
  obtain ⟨n, _, call⟩ := insert_spec step
  exact ⟨n, call⟩

private theorem ordered {r : Records p} (prepared : summarize p = some s) (t : Passes r)
    (l : Indexed r.src.val t.left) (right : Indexed r.tgt.val t.right)
    (moves : Runs (assignStep (assignFn t.left t.right r.tgt.val)) 0 r.ren.val {} t.slots) :
    t.scan = t.refs.foldl (retain t.right) {} ∧ t.refs.map pair = s.pending ∧
      (∀ x ∈ t.refs, Valid x.source ∧ Valid x.target) ∧
      t.refs.length ≤ Bounded.atoms p.src := by
  have rows := aligned l right moves t.packed
  refine ⟨trace_spec rows.length_eq t.compared, compare_spec prepared r.source ?_ r.validSrc ?_
    (fun x _ => images r.source l rows.length_eq.symm x)⟩
  · rw [← r.source, ← r.target, ← r.renames, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact rows.imp fun _ _ h =>
      ⟨List.mem_map_of_mem h.1, List.mem_iff_getElem?.mpr ⟨_, h.2⟩⟩
  · intro c hc
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    have h := (List.forall₂_iff_get.mp rows).2 i (by rwa [rows.length_eq]) hi
    exact r.validTgt _ h.1

abbrev projection := BuiltinFn Reference (Option (Std.Usize × Std.Usize))

theorem provider_projects {x : Reference} (hx : Valid x.source ∧ Valid x.target) :
    Projects projection provider x (pair x) := by
  obtain ⟨a, ha, va⟩ := len_spec hx.1
  obtain ⟨b, hb, vb⟩ := len_spec hx.2
  simp only [Projects, pair, projection, BuiltinFn, provider,
    MerciCapture.Str.Insts.CoreCmpPartialEqStr.eq, eq_spec hx.1 hx.2,
    MerciCapture.core.str.Str.len, ha, hb, bind_tc_ok, beq_iff_eq]
  split
  · rfl
  · exact ⟨a, b, rfl, va, vb⟩

variable {r : Records p}

/-- The extracted passes supply all inputs of RustPreflight.refinement.
The full trace fits by the source atom count, even before deduplication. -/
theorem inputs (prepared : summarize p = some s) (t : Passes r) :
    ∃ c, local_cost r.src t.original t.candidate t.mapBytes = ok c ∧ Local c p ∧
      (∀ y, (t.right y).isSome = true ↔ y ∈ names p.tgt) ∧
      t.scan = t.refs.foldl (retain t.right) {} ∧
      t.refs.length ≤ Std.Usize.max ∧ t.refs.map pair = s.pending ∧
      ∀ x ∈ t.refs, Projects projection provider x (pair x) := by
  obtain ⟨atoms, src, left⟩ := declarations_spec r.validSrc t.source
  obtain ⟨_, tgt, right⟩ := declarations_spec r.validTgt t.target
  obtain ⟨map, moves⟩ := mappings_spec r.validRen t.mapping
  have covered := indexed_pass right
  obtain ⟨scan, order, valid, count⟩ := ordered prepared t (indexed_pass left) covered moves
  rw [r.source] at atoms src
  rw [r.target] at tgt
  rw [r.renames] at map
  refine ⟨_, rfl, ⟨?_, atoms, src, tgt, map⟩, ?_, scan, ?_, order,
    fun x hx => provider_projects (valid x hx)⟩
  · simpa only [Slice.len_val, List.length_map] using
      congrArg List.length r.source
  · rw [← r.target]
    exact covered.covers
  · rw [← atoms] at count
    exact count.trans (by
      rw [← UScalar.max_USize_eq, UScalar.max]
      have := t.original.atoms.hBounds
      omega)

/-- One calculation after comparison suffices for all later word-sized queries. -/
theorem refinement (prepared : summarize p = some s) (t : Passes r) :
    let plan := t.scan.plan
    ∃ (cost : Cost) (bound : plan.kept.length ≤ Std.Usize.max) (cache : Completion Site),
      local_cost r.src t.original t.candidate t.mapBytes = ok cost ∧
      minimum projection cost ⟨plan.kept, bound⟩ (plan.stop.map Reference.site) provider = ok cache ∧
      ∀ d a b : Std.Usize, ∃ answer, fits cache d a b = ok answer ∧
        (answer = true ↔ ∃ (src tgt : Artifact) (ren : List Rename),
          Bounded.boundedAudit (p.src ++ src) (p.tgt ++ tgt) (p.ren ++ ren)
            ⟨d.val, a.val, b.val⟩ = true) := by
  obtain ⟨cost, computed, exactCost, covers, scan, size, order, project⟩ := inputs prepared t
  obtain ⟨bound, cache, result⟩ :=
    RustPreflight.refinement prepared cost exactCost ⟨t.refs, size⟩ pair Reference.site order
      (fun y => (t.right y).isSome) covers projection provider project
  rw [scan]
  exact ⟨cost, bound, cache, computed, result⟩

end Merci.Correspondence.RustAdapter

#print axioms Merci.Correspondence.RustAdapter.provider_projects
#print axioms Merci.Correspondence.RustAdapter.inputs
#print axioms Merci.Correspondence.RustAdapter.refinement
