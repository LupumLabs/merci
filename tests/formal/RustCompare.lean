import RustFold
import RustRecords
import Alignment

/-!
# External references from the captured comparison

An infallible callback accumulates a result during comparison. The list of
occurrences specifies the order of the calls for any such accumulator.
-/
namespace Merci.Correspondence.RustCompare
open Aeneas Aeneas.Std Result
open MerciCapture.audit.correspondence
open Obligations RustFold RustRecords RustText

def callback {S : Type} (step : S → Reference → S) : core.ops.function.FnMut S Reference Bool where
  FnOnceInst := ⟨fun _ _ => ok true⟩
  call_mut state x := ok (true, step state x)

def imageFn : core.ops.function.Fn (Str → Option Str) Str (Option Str) where
  FnMutInst := ⟨⟨fun f a => ok (f a)⟩, fun f a => ok (f a, f)⟩
  call f a := ok (f a)

def occurrence (image : Str → Option Str) (mapping : Std.Usize) :
    (RustAtom × RustAtom) × Nat → Option Reference
  | ((.Reference a, .Reference b), i) =>
    if (image a).isNone then some ⟨a, b, ⟨mapping, ⟨BitVec.ofNat _ i⟩⟩⟩ else none
  | _ => none

def body (image : Str → Option Str) (d : RustDecl) (c : Destination) : List Reference :=
  ((d.atoms.val.zip c.target.atoms.val).zipIdx).filterMap (occurrence image c.mapping)

def occurrences (image : Str → Option Str) (src : Slice RustDecl) (dst : Slice Destination) :
    List Reference :=
  (src.val.zip dst.val).flatMap (fun (d, c) => body image d c)

variable {S : Type} {step : S → Reference → S} {image : Str → Option Str}

open traversal.compare_body.closure.Insts in
private abbrev atomStep (step : S → Reference → S) (image : Str → Option Str)
    (mapping : Std.Usize) (s : S) (j : Std.Usize) (t : RustAtom × RustAtom) :=
  CoreOpsFunctionFnTupleFUsizeSharedAtomSharedAtomResultFError.call
    (callback step) imageFn (mapping, image) (s, j, t)

open traversal.compare_body.closure.Insts in
private theorem atom_step {mapping j : Std.Usize} {a b : RustAtom} {s t : S}
    (run : atomStep step image mapping s j (a, b) = ok (.Ok t)) :
    t = (occurrence image mapping ((a, b), j.val)).toList.foldl step s := by
  cases a <;> cases b <;>
    simp! only [atomStep, CoreOpsFunctionFnTupleFUsizeSharedAtomSharedAtomResultFError.call,
      traversal.compare_atom, callback, imageFn, MerciCapture.Str.Insts.CoreCmpPartialEqStr.eq,
      byteEq, bind_tc_ok, occurrence, Std.Usize.BitVec_ofNat_val] at run ⊢
  case Reference.Reference a b =>
    cases h : image a <;> simp! only [h, bind_tc_ok] at run ⊢ <;>
      split at run <;> cases run <;> simp
  all_goals
    split at run <;> cases run
    rfl

private theorem atoms_run {mapping : Std.Usize} {xs : List (RustAtom × RustAtom)}
    {i : Nat} {s t : S} (run : Runs (atomStep step image mapping) i xs s t) :
    t = ((xs.zipIdx i).filterMap (occurrence image mapping)).foldl step s := by
  induction xs generalizing i s with
  | nil => exact run
  | cons x xs ih =>
    obtain ⟨j, c, hj, call, rest⟩ := run
    rw [ih rest, atom_step call, hj, List.zipIdx_cons, List.filterMap_cons]
    cases occurrence image mapping (x, i) <;> simp

open traversal.compare.closure.Insts in
private abbrev declStep (step : S → Reference → S) (image : Str → Option Str)
    (s : S) (j : Std.Usize) (t : RustDecl × Destination) :=
  CoreOpsFunctionFnTupleFUsizeSharedDeclarationSharedDestinationResultFError.call
    (callback step) imageFn image (s, j, t)

open traversal.compare.closure.Insts in
private theorem decl_step {d : RustDecl} {c : Destination} {j : Std.Usize}
    {s t : S} (run : declStep step image s j (d, c) = ok (.Ok t)) :
    t = (body image d c).foldl step s := by
  simp! only [declStep,
    CoreOpsFunctionFnTupleFUsizeSharedDeclarationSharedDestinationResultFError.call] at run
  split at run
  · cases run
  · rename_i same
    have len : d.atoms.val.length = c.target.atoms.val.length := by simpa using same
    unfold traversal.compare_body at run
    exact atoms_run (mapping := c.mapping) (image := image) (step := step) (paired_spec len run)

private theorem decls_run {rows : List (RustDecl × Destination)} {i : Nat}
    {s t : S} (run : Runs (declStep step image) i rows s t) :
    t = (rows.flatMap (fun (d, c) => body image d c)).foldl step s := by
  induction rows generalizing i s with
  | nil => exact run
  | cons x xs ih =>
    obtain ⟨j, c, _, call, rest⟩ := run
    rw [ih rest, decl_step call, List.flatMap_cons, List.foldl_append]

/-- The callback keeps the original strings and the destination's map slot.
Atom numbering starts at zero in each body. -/
theorem trace_spec {src : Slice RustDecl} {dst : Slice Destination} {start finish : S}
    (len : src.val.length = dst.val.length)
    (run : traversal.compare (callback step) imageFn src dst image start = ok (.Ok finish)) :
    finish = (occurrences image src dst).foldl step start := by
  unfold traversal.compare at run
  exact decls_run (image := image) (step := step) (paired_spec len run)

private theorem body_order {p : Block}
    (images : ∀ a, Valid a → (image a = none ↔ lookup p.ren (text a) = none))
    {d : RustDecl} (vd : ValidDecl d) (c : Destination) :
    (body image d c).map pair =
      ((decl d).atoms.zip (decl c.target).atoms).filterMap (Alignment.externalPair (lookup p.ren)) := by
  simp only [body, List.map_filterMap, decl, List.zip_map, List.filterMap_map]
  conv =>
    rhs
    rw [← List.zipIdx_map_fst 0 (d.atoms.val.zip c.target.atoms.val), List.filterMap_map]
  apply List.filterMap_congr
  rintro ⟨⟨a, b⟩, i⟩ hi
  have valid := vd.2 a (List.of_mem_zip (List.fst_mem_of_mem_zipIdx hi)).1
  cases a <;> cases b <;> try rfl
  rename_i x y
  simp [occurrence, pair, atom, Alignment.externalPair, images x valid]

private theorem body_valid {d : RustDecl} {c : Destination}
    (vd : ValidDecl d) (vc : ValidDecl c.target)
    {x : Reference} (hx : x ∈ body image d c) : Valid x.source ∧ Valid x.target := by
  obtain ⟨⟨⟨a, b⟩, i⟩, mem, h⟩ := List.mem_filterMap.mp hx
  obtain ⟨ha, hb⟩ := List.of_mem_zip (List.fst_mem_of_mem_zipIdx mem)
  have va := vd.2 a ha
  have vb := vc.2 b hb
  cases a <;> cases b <;> simp [occurrence] at h
  obtain ⟨_, rfl⟩ := h
  exact ⟨va, vb⟩

private theorem pending_bound (f : String → Option String) (src dst : Artifact) :
    (Alignment.pending f src dst).length ≤ Bounded.atoms src := by
  induction src generalizing dst with
  | nil => simp [Alignment.pending]
  | cons d ds ih =>
    cases dst with
    | nil => simp [Alignment.pending]
    | cons c cs =>
      simp only [Alignment.pending, List.zip_cons_cons, List.flatMap_cons,
        List.length_append, Bounded.atoms, List.map_cons, List.sum_cons]
      exact Nat.add_le_add ((List.length_filterMap_le _ _).trans (by simp)) (ih cs)

/-- Matching each destination with its mapped source recovers the exact
pending list. Each callback uses two valid strings and one source atom. -/
theorem compare_spec {p : Block} {s : Summary} (prepared : summarize p = some s)
    {src : Slice RustDecl} {dst : Slice Destination}
    {image : Str → Option Str} (source : src.val.map decl = p.src)
    (aligned : List.Forall₂ (fun d c => c ∈ p.tgt ∧ (⟨d.name, c.name⟩ : Rename) ∈ p.ren)
      p.src (dst.val.map fun c => decl c.target))
    (validSrc : ∀ d ∈ src.val, ValidDecl d) (validDst : ∀ c ∈ dst.val, ValidDecl c.target)
    (images : ∀ a, Valid a → (image a = none ↔ lookup p.ren (text a) = none)) :
    (occurrences image src dst).map pair = s.pending ∧
    (∀ x ∈ occurrences image src dst, Valid x.source ∧ Valid x.target) ∧
    (occurrences image src dst).length ≤ Bounded.atoms p.src := by
  have order : (occurrences image src dst).map pair =
      Alignment.pending (lookup p.ren) p.src (dst.val.map fun c => decl c.target) := by
    rw [occurrences, Alignment.pending, ← source, List.zip_map, List.flatMap_map,
      List.map_flatMap]
    apply List.flatMap_congr
    rintro ⟨d, c⟩ mem
    exact body_order images (validSrc d (List.of_mem_zip mem).1) c
  refine ⟨order.trans (Alignment.order prepared aligned), ?_, ?_⟩
  · intro x hx
    unfold occurrences at hx
    obtain ⟨⟨d, c⟩, mem, h⟩ := List.mem_flatMap.mp hx
    obtain ⟨hd, hc⟩ := List.of_mem_zip mem
    exact body_valid (validSrc d hd) (validDst c hc) h
  · rw [← List.length_map (f := pair), order]
    exact pending_bound ..

end Merci.Correspondence.RustCompare

#print axioms Merci.Correspondence.RustCompare.trace_spec
#print axioms Merci.Correspondence.RustCompare.compare_spec
