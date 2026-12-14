import RustCharges
import RustIndex

/-!
# Destinations in source order

Model the two vectors mutated by the mapping callback by their lookups.
Each occupied slot remembers the exact rename position that installed it.
-/
namespace Merci.Correspondence.RustSlots
open Aeneas Aeneas.Std Result
open RustText RustRecords RustFold RustIndex RustCharges
open MerciCapture.audit.correspondence (Destination)

structure Slots where
  atSource : Nat → Option Destination := fun _ => none
  used : Nat → Bool := fun _ => false

private def Slots.put (s : Slots) (i j : Nat) (d : Destination) : Slots where
  atSource k := if k = i then some d else s.atSource k
  used k := k == j || s.used k

private def assign (left right : Index) (target : List RustDecl)
    (s : Slots) (pos : Std.Usize) (r : RustRename) : Checked Unit × Slots :=
  match left (text r.source), right (text r.target) with
  | none, _ => (.Err (.MissingDeclaration .Source pos), s)
  | _, none => (.Err (.MissingDeclaration .Target pos), s)
  | some i, some j =>
    if (s.atSource i).isSome then (.Err (.DuplicateMapping .Source pos), s)
    else if s.used j then (.Err (.DuplicateMapping .Target pos), s)
    else match target[j]? with
    | none => (.Err .Cardinality, s)
    | some d => (.Ok (), s.put i j ⟨d, pos⟩)

def assignFn (left right : Index) (target : List RustDecl) : Assign Slots where
  FnOnceInst := ⟨fun s (pos, r) => ok (assign left right target s pos r).1⟩
  call_mut := fun s (pos, r) => ok (assign left right target s pos r)

variable {src tgt : List RustDecl} {rs : List RustRename} {left right : Index}

private def Sound (src tgt : List RustDecl) (rs : List RustRename) (s : Slots) : Prop :=
  ∀ i c, s.atSource i = some c →
    c.target ∈ tgt ∧ ∃ d r, src[i]? = some d ∧ rs[c.mapping.val]? = some r ∧
      text d.name = text r.source ∧ text c.target.name = text r.target

private theorem put_sound (l : Indexed src left) (t : Indexed tgt right)
    {a b : Slots} {pos : Std.Usize} {r : RustRename}
    (prior : Sound src tgt rs a) (entry : rs[pos.val]? = some r)
    (step : assignStep (assignFn left right tgt) a pos r = ok (.Ok b)) :
    Sound src tgt rs b := by
  have call := assign_spec step
  simp only [assignFn, assign, Result.ok.injEq] at call
  cases hl : left (text r.source) with
  | none => simp [hl] at call
  | some i =>
    cases ht : right (text r.target) with
    | none => simp [hl, ht] at call
    | some j =>
      obtain ⟨d, hd, hn⟩ := l.get _ _ hl
      obtain ⟨c, hc, hm⟩ := t.get _ _ ht
      simp only [hl, ht, hc] at call
      split at call
      · cases call
      split at call
      · cases call
      cases call
      intro k dest h
      by_cases e : k = i
      · subst k
        simp only [Slots.put, ↓reduceIte, Option.some.injEq] at h
        subst dest
        exact ⟨List.mem_iff_getElem?.mpr ⟨j, hc⟩, d, r, hd, entry, hn, hm⟩
      · exact prior k dest (by simpa only [Slots.put, e, ↓reduceIte] using h)

private theorem slots_sound (l : Indexed src left) (t : Indexed tgt right)
    {rest : List RustRename} {i : Nat} {a b : Slots}
    (prior : Sound src tgt rs a) (tail : rs.drop i = rest)
    (run : Runs (assignStep (assignFn left right tgt)) i rest a b) :
    Sound src tgt rs b := by
  induction rest generalizing i a with
  | nil => exact (show b = a from run).symm ▸ prior
  | cons r rest ih =>
    obtain ⟨pos, c, rfl, step, more⟩ := run
    have entry : rs[pos.val]? = some r := by
      rw [← Nat.add_zero pos.val, ← List.getElem?_drop, tail]
      rfl
    have next : rs.drop (pos.val + 1) = rest := by
      rw [← List.drop_drop, tail, List.drop_one, List.tail_cons]
    exact ih (put_sound l t prior entry step) next more

/-- Collecting a vector of optional destinations fails on any hole. -/
def collect (n : Nat) (s : Slots) : Option (List Destination) :=
  (List.range n).mapM s.atSource

private theorem collected {s : Slots} {is : List Nat} {dst : List Destination}
    (run : is.mapM s.atSource = some dst) :
    List.Forall₂ (fun i c => s.atSource i = some c) is dst := by
  induction is generalizing dst with
  | nil => cases run; exact .nil
  | cons i is ih =>
    rw [List.mapM_cons] at run
    cases h : s.atSource i <;> simp only [h, Option.bind_eq_bind, Option.bind] at run
    · cases run
    cases hs : is.mapM s.atSource <;> simp only [hs] at run
    · cases run
    cases run
    exact .cons h (ih hs)

/-- Independently ordered input lists yield the candidate named by each
source's own map entry, with that entry's original diagnostic position. -/
theorem aligned {s : Slots} {dst : List Destination}
    (l : Indexed src left) (t : Indexed tgt right)
    (run : Runs (assignStep (assignFn left right tgt)) 0 rs {} s)
    (packed : collect src.length s = some dst) :
    List.Forall₂ (fun d c => c.target ∈ tgt ∧
      (rs.map rename)[c.mapping.val]? = some ⟨text d.name, text c.target.name⟩) src dst := by
  have sound := slots_sound (rs := rs) l t (by intro _ _ h; cases h) List.drop_zero run
  obtain ⟨len, atSlot⟩ := List.forall₂_iff_get.mp (collected (s := s) (is := List.range src.length) packed)
  simp only [List.length_range] at len
  refine List.forall₂_iff_get.mpr ⟨len, ?_⟩
  intro i hi hj
  have slot := atSlot i (by simpa) hj
  simp only [List.get_eq_getElem, List.getElem_range] at slot
  obtain ⟨member, d, r, hd, hr, hs, ht⟩ := sound _ _ slot
  rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hd
  subst d
  exact ⟨member, by simp [rename, hr, hs, ht]⟩

end Merci.Correspondence.RustSlots

#print axioms Merci.Correspondence.RustSlots.aligned
