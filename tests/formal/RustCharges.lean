import RustFold
import RustRecords

namespace Merci.Correspondence.RustCharges
open Aeneas Aeneas.Std Result
open MerciCapture.audit.correspondence
open RustFold RustRecords RustText

variable {F : Type} {state next start finish : F} {position a b : Std.Usize}

private theorem bind_success {X Y : Type} {p : Result X} {k : X → Result Y} {y : Y}
    (run : (p >>= k) = ok y) : ∃ x, p = ok x ∧ k x = ok y := by
  cases p <;> simp_all

private theorem added {x y limit z : Std.Usize}
    (run : budget.add_bounded x y limit = ok (true, z)) : z.val = x.val + y.val := by
  have spec := Usize.checked_add_bv_spec x y
  simp only [budget.add_bounded, lift, bind_tc_ok] at run
  cases h : x.checked_add y <;> simp only [h] at run spec
  · cases run
  split at run
  · cases run
    exact spec.2.1
  · cases run

abbrev Insert (F : Type) := core.ops.function.FnMut F (Str × Std.Usize × Std.Usize) Bool
abbrev Assign (F : Type) := core.ops.function.FnMut F (Std.Usize × RustRename) (Checked Unit)

/-- Retain successful insertions, including the per-declaration byte charge. -/
def insertStep (f : Insert F) (state : F) (position : Std.Usize) (d : RustDecl) :
    Result (Checked F) :=
  let n := Bounded.bytes [decl d]
  if h : n < 2^UScalarTy.Usize.numBits then do
    let (accepted, next) ← f.call_mut state (d.name, position, Usize.ofNatCore n h)
    if accepted then ok (.Ok next) else fail .assertionFailure
  else fail .integerOverflow

def assignStep (f : Assign F) (state : F) (position : Std.Usize) (r : RustRename) :
    Result (Checked F) := do
  let (outcome, next) ← f.call_mut state (position, r)
  match outcome with
  | .Ok _ => ok (.Ok next)
  | .Err e => ok (.Err e)

theorem insert_spec {f : Insert F} {d : RustDecl}
    (run : insertStep f state position d = ok (.Ok next)) :
    ∃ n : Std.Usize, n.val = Bounded.bytes [decl d] ∧
      f.call_mut state (d.name, position, n) = ok (true, next) := by
  dsimp only [insertStep] at run
  split at run
  · obtain ⟨⟨_|_, s⟩, call, done⟩ := bind_success run
    · cases done
    · cases done
      exact ⟨_, Usize.ofNatCore_val_eq _, call⟩
  · cases run

theorem assign_spec {f : Assign F} {r : RustRename}
    (run : assignStep f state position r = ok (.Ok next)) :
    f.call_mut state (position, r) = ok (.Ok (), next) := by
  unfold assignStep at run
  obtain ⟨⟨_|_, s⟩, call, done⟩ := bind_success run
  · cases done
    exact call
  · cases done

section Mappings
variable {f : Assign F}

open traversal.mappings.closure.Insts in
private abbrev mapping (f : Assign F) (limit : Std.Usize) (s : Std.Usize × F)
    (i : Std.Usize) (r : RustRename) :=
  CoreOpsFunctionFnTuplePairUsizeFUsizeSharedRenameResultPairUsizeFError.call f limit (s, i, r)

open traversal.mappings.closure.Insts in
private theorem mapping_spec {r : RustRename} {before after : Std.Usize}
    (valid : ValidRename r)
    (run : mapping f b (before, state) position r = ok (.Ok (after, next))) :
    after.val = before.val + ((rename r).source.utf8ByteSize + (rename r).target.utf8ByteSize) ∧
      assignStep f state position r = ok (.Ok next) := by
  obtain ⟨x, hx, vx⟩ := len_spec valid.1
  obtain ⟨y, hy, vy⟩ := len_spec valid.2
  simp! only [mapping, CoreOpsFunctionFnTuplePairUsizeFUsizeSharedRenameResultPairUsizeFError.call,
    MerciCapture.core.str.Str.is_empty, byteEmpty, MerciCapture.core.str.Str.len, hx, hy, bind_tc_ok] at run
  split at run
  · cases run
  split at run
  · cases run
  obtain ⟨⟨_|_, m⟩, src, run⟩ := bind_success run
  · cases run
  obtain ⟨⟨_|_, n⟩, tgt, run⟩ := bind_success run
  · cases run
  obtain ⟨⟨_|_, s⟩, call, done⟩ := bind_success run
  · cases done
    exact ⟨by rw [added tgt, added src, vx, vy, Nat.add_assoc]; rfl,
      by simp! only [assignStep, call, bind_tc_ok]⟩
  · cases done

private theorem mappings_run {rs : List RustRename} {i : Nat} {before cost : Std.Usize}
    (valid : ∀ r ∈ rs, ValidRename r)
    (run : Runs (mapping f b) i rs (before, start) (cost, finish)) :
    cost.val = before.val + Bounded.mapBytes (rs.map rename) ∧
      Runs (assignStep f) i rs start finish := by
  induction rs generalizing before start i with
  | nil =>
    cases run
    exact ⟨rfl, rfl⟩
  | cons r rs ih =>
    obtain ⟨head, tail⟩ := List.forall_mem_cons.mp valid
    obtain ⟨j, ⟨m, s⟩, hj, step, rest⟩ := run
    obtain ⟨amount, call⟩ := mapping_spec head step
    obtain ⟨total, calls⟩ := ih tail rest
    exact ⟨by simp only [total, amount, Bounded.mapBytes, List.map_cons, List.sum_cons,
      Nat.add_assoc], j, s, hj, call, calls⟩

theorem mappings_spec {rs : Slice RustRename} {cost : Std.Usize}
    (valid : ∀ r ∈ rs.val, ValidRename r)
    (run : traversal.mappings f rs b start = ok (.Ok (cost, finish))) :
    cost.val = Bounded.mapBytes (rs.val.map rename) ∧
      Runs (assignStep f) 0 rs.val start finish := by
  unfold traversal.mappings at run
  obtain ⟨total, calls⟩ := mappings_run (f := f) (b := b) valid (fold_spec run)
  exact ⟨by simpa using total, calls⟩

end Mappings

section Declarations
open traversal (Totals)
open traversal.declarations.closure.closure.Insts
open traversal.charge.closure.Insts
open traversal.declarations.closure.Insts

variable {f : Insert F} {side : Side} {before after : Totals} {d : RustDecl}

private abbrev atomSize (f : Insert F) := CoreOpsFunctionFnTupleSharedAtomUsize f

private theorem atom_size (f : Insert F) {x : RustAtom} (valid : ValidAtom x) :
    ∃ n, (atomSize f).call () x = ok n ∧ n.val = Bounded.atomBytes (atom x) := by
  cases x with
  | Value s | Reference s => exact len_spec (r := s) valid

private abbrev atomStep (f : Insert F) (b : Std.Usize) (side : Side) (s : Totals)
    (i : Std.Usize) (x : RustAtom) :=
  CoreOpsFunctionFnTupleTotalsUsizeSharedTResultTotalsError.call
    (atomSize f) ((), b, side) (s, i, x)

private theorem atoms_run {xs : List RustAtom} {i : Nat}
    (valid : ∀ x ∈ xs, ValidAtom x)
    (run : Runs (atomStep f b side) i xs before after) :
    after.atoms.val = before.atoms.val ∧
    after.bytes.val = before.bytes.val + ((xs.map atom).map Bounded.atomBytes).sum := by
  induction xs generalizing before i with
  | nil =>
    cases run
    exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    obtain ⟨head, tail⟩ := List.forall_mem_cons.mp valid
    obtain ⟨j, mid, _, step, rest⟩ := run
    obtain ⟨n, size, amount⟩ := atom_size f head
    unfold atomStep CoreOpsFunctionFnTupleTotalsUsizeSharedTResultTotalsError.call at step
    obtain ⟨k, call, step⟩ := bind_success step
    have eq : k = n := ok.inj (call.symm.trans size)
    subst k
    obtain ⟨⟨_|_, m⟩, charge, done⟩ := bind_success step
    · cases done
    cases done
    obtain ⟨count, total⟩ := ih tail rest
    exact ⟨count, by simp only [total, added charge, amount, List.map_cons, List.sum_cons,
      Nat.add_assoc]⟩

private theorem charge_spec (valid : ValidDecl d)
    (run : traversal.charge (atomSize f) before d.name d.atoms () position side (a, b) =
      ok (.Ok after)) :
    after.atoms.val = before.atoms.val + (decl d).atoms.length ∧
    after.bytes.val = before.bytes.val + Bounded.bytes [decl d] := by
  obtain ⟨n, size, amount⟩ := len_spec valid.1
  simp! only [traversal.charge, MerciCapture.core.str.Str.is_empty, byteEmpty,
    MerciCapture.core.str.Str.len, size, bind_tc_ok] at run
  split at run
  · cases run
  split at run
  · cases run
  obtain ⟨⟨_|_, atoms⟩, count, run⟩ := bind_success run
  · cases run
  obtain ⟨⟨_|_, bytes⟩, named, run⟩ := bind_success run
  · cases run
  obtain ⟨ca, cb⟩ := atoms_run (f := f) (b := b) (side := side) valid.2 (fold_spec run)
  simp only [ca, cb, added count, Slice.len_val, Slice.length, added named, amount,
    Bounded.bytes, decl, List.length_map, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.add_zero, Nat.add_assoc, and_self]

private abbrev declaration (f : Insert F) (side : Side) (a b : Std.Usize) (s : Totals × F)
    (i : Std.Usize) (d : RustDecl) :=
  CoreOpsFunctionFnTuplePairTotalsFUsizeSharedDeclarationResultPairTotalsFError.call
    f (side, a, b) (s, i, d)

private theorem declaration_spec (valid : ValidDecl d)
    (run : declaration f side a b (before, state) position d = ok (.Ok (after, next))) :
    after.atoms.val = before.atoms.val + (decl d).atoms.length ∧
    after.bytes.val = before.bytes.val + Bounded.bytes [decl d] ∧
    insertStep f state position d = ok (.Ok next) := by
  simp! only [declaration,
    CoreOpsFunctionFnTuplePairTotalsFUsizeSharedDeclarationResultPairTotalsFError.call] at run
  obtain ⟨cost|e, charge, run⟩ := bind_success run
  · obtain ⟨count, bytes⟩ := charge_spec valid charge
    obtain ⟨n, diff, value, _⟩ := WP.spec_imp_exists
      (Usize.sub_spec (x := cost.bytes) (y := before.bytes) (by omega))
    simp! only [diff, bind_tc_ok] at run
    obtain ⟨⟨_|_, s⟩, call, done⟩ := bind_success run
    · cases done
    cases done
    refine ⟨count, bytes, ?_⟩
    have size : Bounded.bytes [decl d] = n.val := by omega
    dsimp only [insertStep]
    rw [size, dif_pos n.hBounds]
    simp! only [show Usize.ofNatCore n.val n.hBounds = n from rfl, call, bind_tc_ok, ↓reduceIte]
  · cases run

private theorem declarations_run {ds : List RustDecl} {i : Nat} {cost : Totals}
    (valid : ∀ d ∈ ds, ValidDecl d)
    (run : Runs (declaration f side a b) i ds (before, start) (cost, finish)) :
    cost.atoms.val = before.atoms.val + Bounded.atoms (ds.map decl) ∧
    cost.bytes.val = before.bytes.val + Bounded.bytes (ds.map decl) ∧
      Runs (insertStep f) i ds start finish := by
  induction ds generalizing before start i with
  | nil =>
    cases run
    exact ⟨rfl, rfl, rfl⟩
  | cons d ds ih =>
    obtain ⟨head, tail⟩ := List.forall_mem_cons.mp valid
    obtain ⟨j, ⟨m, s⟩, hj, step, rest⟩ := run
    obtain ⟨count, amount, call⟩ := declaration_spec head step
    obtain ⟨ca, cb, calls⟩ := ih tail rest
    refine ⟨?_, ?_, j, s, hj, call, calls⟩
    · simp only [ca, count, Bounded.atoms, List.map_cons, List.sum_cons, Nat.add_assoc]
    · simp only [cb, amount, Bounded.bytes, List.map_cons, List.sum_cons, List.map_nil,
        List.sum_nil, Nat.add_zero, Nat.add_assoc]

theorem declarations_spec {ds : Slice RustDecl} {cost : Totals}
    (valid : ∀ d ∈ ds.val, ValidDecl d)
    (run : traversal.declarations f ds side a b start = ok (.Ok (cost, finish))) :
    cost.atoms.val = Bounded.atoms (ds.val.map decl) ∧
    cost.bytes.val = Bounded.bytes (ds.val.map decl) ∧
      Runs (insertStep f) 0 ds.val start finish := by
  unfold traversal.declarations at run
  obtain ⟨ca, cb, calls⟩ :=
    declarations_run (f := f) (side := side) (a := a) (b := b) valid (fold_spec run)
  exact ⟨by simpa using ca, by simpa using cb, calls⟩

end Declarations
end Merci.Correspondence.RustCharges

#print axioms Merci.Correspondence.RustCharges.declarations_spec
#print axioms Merci.Correspondence.RustCharges.mappings_spec
