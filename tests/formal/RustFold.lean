import Completion.Kernel

namespace Merci.Correspondence.RustFold
open Aeneas Aeneas.Std Result
open MerciCapture.audit.correspondence

abbrev Checked (S : Type) := core.result.Result S MerciCapture.audit.correspondence.Error

/-- A successful callback at every position, threading the returned state. -/
def Runs {S T : Type} (step : S → Std.Usize → T → Result (Checked S)) :
    Nat → List T → S → S → Prop
  | _, [], a, b => b = a
  | i, x :: xs, a, b => ∃ (j : Std.Usize) (c : S),
      j.val = i ∧ step a j x = ok (.Ok c) ∧ Runs step (i + 1) xs c b

variable {T U S F : Type} {xs : Slice T} {ys : Slice U} {a b : S} {env : F}

private theorem loop_spec {f : core.ops.function.Fn F (S × Std.Usize × T) (Checked S)}
    (j : Std.Usize) (rest : List T) (rows : xs.val.drop j.val = rest)
    (run : traversal.fold_records_loop f ⟨⟨xs, j.val⟩, j⟩ a env = ok (.Ok b)) :
    Runs (fun s i x => f.call env (s, i, x)) j.val rest a b := by
  unfold traversal.fold_records_loop at run
  induction rest generalizing j a with
  | nil =>
    have past := List.drop_eq_nil_iff.mp rows
    have done : core.slice.iter.IteratorSliceIter.next ⟨xs, j.val⟩ =
        ok (none, ⟨xs, j.val⟩) := by
      simp [core.slice.iter.IteratorSliceIter.next, Nat.not_lt.mpr past]
    rw [loop.eq_def] at run
    simp! only [traversal.fold_records_loop.body,
      core.iter.adapters.enumerate.IteratorEnumerate.next,
      core.iter.traits.iterator.IteratorSliceIter, done, bind_tc_ok] at run
    cases run
    rfl
  | cons x rest ih =>
    have hi : j.val < xs.val.length := by
      by_contra! past
      rw [List.drop_eq_nil_of_le past] at rows
      contradiction
    rw [List.drop_eq_getElem_cons hi] at rows
    obtain ⟨rfl, tail⟩ := List.cons.inj rows
    have next : core.slice.iter.IteratorSliceIter.next ⟨xs, j.val⟩ =
        ok (some xs.val[j.val], ⟨xs, j.val + 1⟩) := by
      simp [core.slice.iter.IteratorSliceIter.next, hi]
      rfl
    obtain ⟨k, inc, val⟩ := WP.spec_imp_exists
      (Usize.add_spec (x := j) (y := 1#usize) (by simpa using hi.trans_le xs.property))
    change k.val = j.val + 1 at val
    rw [loop.eq_def] at run
    simp! only [traversal.fold_records_loop.body,
      core.iter.adapters.enumerate.IteratorEnumerate.next,
      core.iter.traits.iterator.IteratorSliceIter, next, bind_tc_ok, inc] at run
    cases call : f.call env (a, j, xs.val[j.val]) with
    | fail _ | div => simp! [call] at run
    | ok r =>
      cases r with
      | Err _ => simp! [call] at run
      | Ok c =>
        refine ⟨j, c, rfl, call, ?_⟩
        simp! only [call, bind_tc_ok] at run
        rw [← val] at run tail ⊢
        exact ih k tail run

/-- Successful enumeration visits the entire slice in order starting at zero. -/
theorem fold_spec {f : core.ops.function.Fn F (S × Std.Usize × T) (Checked S)}
    (run : traversal.fold_records f xs a env = ok (.Ok b)) :
    Runs (fun s i x => f.call env (s, i, x)) 0 xs.val a b :=
  loop_spec (xs := xs) (f := f) (env := env) 0#usize xs.val rfl run

variable {f : core.ops.function.Fn F (S × Std.Usize × T × U) (Checked S)}

private theorem paired_rows (rest : List T) (i : Nat) (len : rest.length + i = ys.val.length)
    (run : Runs (fun s j x => do
      let y ← ys.index_usize j
      f.call env (s, j, x, y)) i rest a b) :
    Runs (fun s j p => f.call env (s, j, p.1, p.2)) i (rest.zip (ys.val.drop i)) a b := by
  induction rest generalizing i a with
  | nil => exact run
  | cons x rest ih =>
    obtain ⟨j, c, rfl, head, tail⟩ := run
    rw [List.length_cons] at len
    have hi : j.val < ys.val.length := by omega
    obtain ⟨_, get, rfl⟩ := WP.spec_imp_exists (ys.index_usize_spec j hi)
    simp only [get, bind_tc_ok] at head
    rw [List.drop_eq_getElem_cons hi, List.zip_cons_cons]
    exact ⟨j, c, rfl, head, ih _ (by omega) tail⟩

/-- With equal lengths, the indexed lookup supplies exactly the zipped partner. -/
theorem paired_spec (len : xs.val.length = ys.val.length)
    (run : traversal.paired f xs ys a env = ok (.Ok b)) :
    Runs (fun s i p => f.call env (s, i, p.1, p.2)) 0 (xs.val.zip ys.val) a b := by
  unfold traversal.paired at run
  exact paired_rows (f := f) (env := env) (ys := ys) xs.val 0 len (fold_spec run)

end Merci.Correspondence.RustFold

#print axioms Merci.Correspondence.RustFold.fold_spec
#print axioms Merci.Correspondence.RustFold.paired_spec
