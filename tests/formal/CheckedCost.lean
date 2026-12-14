import Completion.Kernel

namespace Merci.Correspondence.RustPreflight
open Aeneas Aeneas.Std MerciCapture.audit.correspondence.link.completion

/-- Charging one provider either gives exact totals or exceeds the machine limit. -/
theorem charge_spec (c : Cost) (s t : Std.Usize) :
    ∃ o, c.with_provider s t = .ok o ∧
    match o with
    | some d =>
      d.declarations.val = c.declarations.val + 1 ∧
      d.atoms.val = c.atoms.val + 1 ∧
      d.source.val = c.source.val + s.val ∧
      d.target.val = c.target.val + t.val ∧
      d.map.val = c.map.val + (s.val + t.val)
    | none =>
      Std.Usize.max < c.declarations.val + 1 ∨
      Std.Usize.max < c.atoms.val + 1 ∨
      Std.Usize.max < c.source.val + s.val ∨
      Std.Usize.max < c.target.val + t.val ∨
      Std.Usize.max < c.map.val + (s.val + t.val) := by
  simp only [Cost.with_provider, lift, bind_tc_ok]
  have hd := Usize.checked_add_bv_spec c.declarations 1#usize
  have ha := Usize.checked_add_bv_spec c.atoms 1#usize
  have hs := Usize.checked_add_bv_spec c.source s
  have ht := Usize.checked_add_bv_spec c.target t
  have hm := Usize.checked_add_bv_spec c.map s
  cases d : c.declarations.checked_add 1#usize <;> simp [d] at hd
  · exact ⟨none, by cases c.map.checked_add s <;> rfl, by simp [hd]⟩
  cases a : c.atoms.checked_add 1#usize <;> simp [a] at ha
  · exact ⟨none, by cases c.map.checked_add s <;> rfl, by simp [ha]⟩
  cases src : c.source.checked_add s <;> simp [src] at hs
  · exact ⟨none, by cases c.map.checked_add s <;> rfl, by simp [hs]⟩
  cases tgt : c.target.checked_add t <;> simp [tgt] at ht
  · exact ⟨none, by cases c.map.checked_add s <;> rfl, by simp [ht]⟩
  -- The map charges source and target in two checked additions.
  cases m : c.map.checked_add s with
  | none =>
    refine ⟨none, rfl, ?_⟩
    simp only [m] at hm
    dsimp only
    omega
  | some sum =>
    have hmt := Usize.checked_add_bv_spec sum t
    simp only [m] at hm
    simp only [bind_tc_ok]
    cases mt : sum.checked_add t <;> refine ⟨_, rfl, ?_⟩ <;>
      simp only [mt] at hmt <;> dsimp only <;> omega

end Merci.Correspondence.RustPreflight

#print axioms Merci.Correspondence.RustPreflight.charge_spec
