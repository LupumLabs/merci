import Merci.Correspondence.Sound

/-!
# Shrinking a deferred reference list without changing the first refusal

For a fixed whole map the successful reference pairs form a partial
injection. Keep the first occurrence of each new pair. At the first
incompatible pair, keep that occurrence and discard everything after it.
If the earlier pair passed, this one cannot pass. If the earlier pair
failed, its refusal already wins.

The observation here is the exact first failing pending record. Declaration
indexing, resource charges and formation of the map must still run separately.
-/
namespace Merci.Correspondence.Prefix
open List

-- An occurrence may carry arbitrary data, including map and atom indices.
variable {α : Type} (pair : α → Rename)

def PartialInjection (check : Rename → Bool) : Prop :=
  ∀ a b, check a = true → check b = true → (a.source = b.source ↔ a.target = b.target)

def firstBad (check : Rename → Bool) (rs : List α) :=
  rs.find? fun o => !(check (pair o))

def conflict (seen : List Rename) (r : Rename) : Bool :=
  seen.any fun s => s.source == r.source || s.target == r.target

/-- A specification using lists. An implementation can index by source and
target separately to avoid repeated linear scans. -/
def compactAux (seen : List Rename) : List α → List α
  | [] => []
  | o :: os =>
      if (pair o) ∈ seen then compactAux seen os
      else if conflict seen (pair o) then [o]
      else o :: compactAux ((pair o) :: seen) os

def compact (rs : List α) := compactAux pair [] rs

private theorem compactAux_first {check : Rename → Bool} (good : PartialInjection check)
    (rs : List α) (seen : List Rename) (past : ∀ r ∈ seen, check r = true) :
    firstBad pair check (compactAux pair seen rs) = firstBad pair check rs := by
  induction rs generalizing seen with
  | nil => rfl
  | cons o os ih =>
    rw [compactAux]
    split
    · rename_i old
      rw [ih seen past]
      simp [firstBad, past _ old]
    · rename_i new
      split
      · rename_i clash
        have fails : check (pair o) = false := by
          rw [← Bool.not_eq_true]
          intro yes
          obtain ⟨r, hr, witness⟩ := any_eq_true.mp clash
          simp only [Bool.or_eq_true, beq_iff_eq] at witness
          have key := good r (pair o) (past r hr) yes
          have eq : r = (pair o) := by
            have a := witness.elim id key.mpr
            have b := key.mp a
            cases r
            cases (pair o)
            simp_all
          exact new (eq ▸ hr)
        simp [firstBad, fails]
      · cases answer : check (pair o) with
        | false => simp [firstBad, answer]
        | true =>
          have all : ∀ r ∈ (pair o) :: seen, check r = true := by
            intro r hr
            rcases mem_cons.mp hr with rfl | hr
            · exact answer
            · exact past r hr
          simpa [firstBad, find?_cons, answer] using ih _ all

/-- The coordinates of the first failing pair are preserved, including
when an incompatible earlier demand makes later success impossible. -/
theorem firstBad_compact {check : Rename → Bool} (good : PartialInjection check)
    (rs : List α) : firstBad pair check (compact pair rs) = firstBad pair check rs :=
  compactAux_first pair good rs [] (by simp)

private theorem selects {seen : List Rename} {r : Rename} (h : ¬conflict seen r = true)
    (key : Rename → String) (which : key = Rename.source ∨ key = Rename.target) :
    key r ∉ seen.map key := by
  intro e
  obtain ⟨s, hs, he⟩ := mem_map.mp e
  apply h
  apply any_eq_true.mpr
  refine ⟨s, hs, ?_⟩
  rcases which with rfl | rfl <;> simp [he]

/-- All retained occurrences except a possible final conflict have fresh
sources and fresh targets. -/
private theorem count (key : Rename → String)
    (which : key = Rename.source ∨ key = Rename.target) (rs : List α) (seen : List Rename) :
    ∃ keys : List String, keys.Nodup ∧ keys ⊆ rs.map (fun o => key (pair o)) ∧
      (∀ x ∈ keys, x ∉ seen.map key) ∧ (compactAux pair seen rs).length ≤ keys.length + 1 := by
  induction rs generalizing seen with
  | nil => exact ⟨[], by simp [compactAux]⟩
  | cons o os ih =>
    rw [compactAux]
    split
    · obtain ⟨keys, nd, sub, old, le⟩ := ih seen
      exact ⟨keys, nd, fun x hx => mem_cons_of_mem _ (sub hx), old, le⟩
    · split
      · exact ⟨[], by simp⟩
      · rename_i clear
        obtain ⟨keys, nd, sub, old, le⟩ := ih ((pair o) :: seen)
        refine ⟨key (pair o) :: keys, nodup_cons.mpr ⟨?_, nd⟩, ?_, ?_, ?_⟩
        · exact fun h => old _ h mem_cons_self
        · intro x hx
          rcases mem_cons.mp hx with e | hx
          · exact mem_cons.mpr (.inl e)
          · exact mem_cons_of_mem _ (sub hx)
        · intro x hx
          rcases mem_cons.mp hx with rfl | hx
          · exact selects clear key which
          · exact fun h => old _ hx (mem_cons_of_mem _ h)
        · simp only [length_cons]
          omega

/-- One extra record suffices beyond either key count. The key lists
may be arbitrary supersets, for example the distinct names actually seen. -/
theorem size (rs : List α) (sources targets : List String)
    (hs : ∀ o ∈ rs, (pair o).source ∈ sources) (ht : ∀ o ∈ rs, (pair o).target ∈ targets) :
    (compact pair rs).length ≤ min sources.length targets.length + 1 := by
  have cap (key : Rename → String) (which : key = Rename.source ∨ key = Rename.target)
      (keys : List String) (cover : ∀ o ∈ rs, key (pair o) ∈ keys) :
      (compact pair rs).length ≤ keys.length + 1 := by
    obtain ⟨used, nd, sub, _, le⟩ := count pair key which rs []
    have inc : used ⊆ keys := by
      intro x hx
      obtain ⟨o, ho, rfl⟩ := mem_map.mp (sub hx)
      exact cover o ho
    exact Nat.le_trans le (Nat.add_le_add_right (subperm_of_subset nd inc).length_le 1)
  have l := cap _ (.inl rfl) sources hs
  have r := cap _ (.inr rfl) targets ht
  omega

/-- Use exactly the reference check of the bundled audit. -/
def accepts (m : List Rename) (r : Rename) :=
  corresponds (m.map Rename.source) (m.map Rename.target) m (.reference r.source) (.reference r.target)

private theorem unique {m : List Rename} (nd : (m.map Rename.target).Nodup)
    {x y z : String} (hx : lookup m x = some z) (hy : lookup m y = some z) : x = y := by
  obtain ⟨a, ha, rfl, ea⟩ := lookup_eq_some hx
  obtain ⟨b, hb, rfl, eb⟩ := lookup_eq_some hy
  let rev (r : Rename) := Rename.mk r.target r.source
  have ns : ((m.map rev).map Rename.source).Nodup := by
    rw [map_map]
    exact nd
  have first : lookup (m.map rev) a.target = some a.source :=
    lookup_of_mem ns (mem_map_of_mem ha)
  have second : lookup (m.map rev) b.target = some b.source :=
    lookup_of_mem ns (mem_map_of_mem hb)
  rw [ea] at first
  rw [eb] at second
  exact Option.some.inj (first.symm.trans second)

private theorem image {m : List Rename} {x y : String} (hx : lookup m x = some y) :
    y ∈ m.map Rename.target := by
  obtain ⟨a, ha, _, ea⟩ := lookup_eq_some hx
  exact mem_map.mpr ⟨a, ha, ea⟩

/-- Unchanged externals are exactly where the no-capture check is needed
to obtain the target half of partial injectivity. -/
theorem partial_injection {m : List Rename} (nd : (m.map Rename.target).Nodup) :
    PartialInjection (accepts m) := by
  intro a b ha hb
  unfold accepts at ha hb
  by_cases sa : a.source ∈ m.map Rename.source <;>
    by_cases sb : b.source ∈ m.map Rename.source <;>
    simp only [corresponds, sa, sb, if_true, if_false, Bool.and_eq_true, beq_iff_eq,
      Bool.not_eq_true', decide_eq_false_iff_not] at ha hb
  · constructor
    · intro eq
      rw [eq] at ha
      exact Option.some.inj (ha.symm.trans hb)
    · intro eq
      rw [eq] at ha
      exact unique nd ha hb
  · exact iff_of_false (fun eq => sb (eq ▸ sa)) (fun eq => hb.2 (eq ▸ image ha))
  · exact iff_of_false (fun eq => sa (eq.symm ▸ sb)) (fun eq => ha.2 (eq.symm ▸ image hb))
  · rw [ha.1, hb.1]

theorem first_refusal {m : List Rename} (nd : (m.map Rename.target).Nodup)
    (rs : List α) :
    firstBad pair (accepts m) (compact pair rs) = firstBad pair (accepts m) rs :=
  firstBad_compact pair (partial_injection nd) rs

end Merci.Correspondence.Prefix

#print axioms Merci.Correspondence.Prefix.firstBad_compact
#print axioms Merci.Correspondence.Prefix.size
#print axioms Merci.Correspondence.Prefix.partial_injection
#print axioms Merci.Correspondence.Prefix.first_refusal
