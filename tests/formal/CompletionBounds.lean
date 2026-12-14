import EarlyRefusal
import Bounded

/-!
# Least cost of completing a prepared block

A changed pair forces its entry in the suffix map. Coverage charges
each endpoint again in its own artifact.
One empty value supplies the mandatory atom at zero additional bytes.
-/
namespace Merci.Correspondence.Completion
open List Obligations Bounded

def endpointBytes (m : List Rename) (key : Rename → String) : Nat :=
  (m.map (fun r => (key r).utf8ByteSize)).sum

/-- The canonical additions attain all three costs on each side. -/
theorem provider_cost (m : List Rename) (key : Rename → String) :
    (providers m key).length = m.length ∧
    atoms (providers m key) = m.length ∧
    bytes (providers m key) = endpointBytes m key := by
  simp [providers, atoms, bytes, atomBytes, endpointBytes, Function.comp_def,
    map_const', sum_replicate_nat]

private theorem sum_le {m ren : List Rename} (sub : m.Subperm ren) (f : Rename → Nat) :
    (m.map f).sum ≤ (ren.map f).sum := by
  have p := subperm_append_diff_self_of_count_le (subperm_ext_iff.mp sub)
  rw [← (p.map f).sum_nat, map_append, sum_append]
  exact Nat.le_add_right ..

private theorem body_cost (a : Artifact) (ne : ∀ d ∈ a, d.atoms ≠ []) :
    a.length ≤ atoms a ∧ ((names a).map String.utf8ByteSize).sum ≤ bytes a := by
  induction a with
  | nil => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | cons d ds ih =>
    obtain ⟨ha, hb⟩ := ih fun e he => ne e (mem_cons_of_mem _ he)
    have pos := length_pos_iff.mpr (ne d mem_cons_self)
    simp only [atoms, bytes, names, map_cons, sum_cons, length_cons] at ha hb ⊢
    omega

private theorem side {m ren : List Rename} {a b : Artifact} (key : Rename → String)
    (sub : m.Subperm ren) (cover : (ren.map key).Perm (names b)) (wf : wellFormed (a ++ b)) :
    m.length ≤ b.length ∧ m.length ≤ atoms b ∧ endpointBytes m key ≤ bytes b := by
  have len : m.length ≤ b.length := by
    have eq : ren.length = b.length := by simpa [names] using cover.length_eq
    exact eq ▸ sub.length_le
  simp only [wellFormed, Bool.and_eq_true, all_eq_true, Bool.not_eq_true',
    isEmpty_eq_false_iff] at wf
  obtain ⟨ha, hb⟩ := body_cost b fun d hd => (wf.1.2 d (mem_append_right _ hd)).2
  refine ⟨len, Nat.le_trans len ha, Nat.le_trans ?_ hb⟩
  rw [← (cover.map String.utf8ByteSize).sum_nat, map_map]
  exact sum_le sub _

/-- Each cost is necessary even for suffixes that fail in isolation. -/
theorem minimal {p : Block} {s : Summary} (h : summarize p = some s)
    {src tgt : Artifact} {ren : List Rename}
    (ok : audit (p.src ++ src) (p.tgt ++ tgt) (p.ren ++ ren) = true) :
    (required s).length ≤ src.length ∧ (required s).length ≤ tgt.length ∧
    (required s).length ≤ ren.length ∧
    (required s).length ≤ atoms src ∧ (required s).length ≤ atoms tgt ∧
    endpointBytes (required s) Rename.source ≤ bytes src ∧
    endpointBytes (required s) Rename.target ≤ bytes tgt ∧
    mapBytes (required s) ≤ mapBytes ren := by
  have sub := subperm_of_subset (required_nodup s) (forced h ok)
  obtain ⟨cs, ct⟩ := coverage ok
  obtain ⟨fs, ft, _⟩ := audit_iff.mp ok
  obtain ⟨ns, ats, bs⟩ := side _ sub cs fs
  obtain ⟨nt, att, bt⟩ := side _ sub ct ft
  exact ⟨ns, nt, sub.length_le, ats, att, bs, bt, sum_le sub _⟩

/-- The original block and the least possible additions must fit together. -/
def room (p : Block) (s : Summary) (l : Limits) : Prop :=
  let m := required s
  p.src.length + m.length ≤ l.declarations ∧
  p.tgt.length + m.length ≤ l.declarations ∧
  p.ren.length + m.length ≤ l.declarations ∧
  atoms p.src + m.length ≤ l.atoms ∧
  atoms p.tgt + m.length ≤ l.atoms ∧
  bytes p.src + endpointBytes m Rename.source ≤ l.bytes ∧
  bytes p.tgt + endpointBytes m Rename.target ≤ l.bytes ∧
  mapBytes p.ren + mapBytes m ≤ l.bytes

private theorem atoms_append (a b : Artifact) : atoms (a ++ b) = atoms a + atoms b := by
  simp [atoms, sum_append]

private theorem bytes_append (a b : Artifact) : bytes (a ++ b) = bytes a + bytes b := by
  simp [bytes, sum_append]

private theorem mapBytes_append (m n : List Rename) :
    mapBytes (m ++ n) = mapBytes m + mapBytes n := by
  simp [mapBytes, sum_append]

/-- A raw suffix, possibly empty, can pass exactly when the pending pairs
are compatible and the canonical additions fit. -/
theorem bounded_completion_iff {p : Block} {s : Summary} (h : summarize p = some s) (l : Limits) :
    (∃ (src tgt : Artifact) (ren : List Rename),
      boundedAudit (p.src ++ src) (p.tgt ++ tgt) (p.ren ++ ren) l = true) ↔
    feasible s ∧ room p s l := by
  simp only [boundedAudit, Bool.and_eq_true, decide_eq_true_eq, length_append,
    atoms_append, bytes_append, mapBytes_append, room]
  constructor
  · rintro ⟨src, tgt, ren, ok, caps⟩
    have lower := minimal h ok
    exact ⟨necessary h ok, by omega⟩
  · rintro ⟨f, caps⟩
    refine ⟨_, _, _, witness h f, ?_⟩
    obtain ⟨ns, ats, bs⟩ := provider_cost (required s) Rename.source
    obtain ⟨nt, att, bt⟩ := provider_cost (required s) Rename.target
    rwa [ns, nt, ats, att, bs, bt]

/-- Preflight uses only the retained changes and the local totals. A stop
rules out all completions. Otherwise compare the three cached minima. -/
def canComplete (p : Block) (s : Summary) (l : Limits) : Bool :=
  let plan := EarlyRefusal.scan id s.ren s.pending
  let m := plan.kept.filter fun r => r.source != r.target
  plan.stop.isNone && decide (
    p.src.length + m.length ≤ l.declarations ∧
    atoms p.src + m.length ≤ l.atoms ∧
    max (max (bytes p.src + endpointBytes m Rename.source)
      (bytes p.tgt + endpointBytes m Rename.target)) (mapBytes p.ren + mapBytes m) ≤ l.bytes)

/-- The scan and three minimum costs decide existence at any finite budget. -/
theorem preflight_iff {p : Block} {s : Summary} (h : summarize p = some s) (l : Limits) :
    canComplete p s l = true ↔ ∃ (src tgt : Artifact) (ren : List Rename),
      boundedAudit (p.src ++ src) (p.tgt ++ tgt) (p.ren ++ ren) l = true := by
  have scan : (EarlyRefusal.scan id s.ren s.pending).stop = none ↔ feasible s := by
    simpa using EarlyRefusal.no_stop_iff id s.ren s.pending
  rw [bounded_completion_iff h]
  simp only [canComplete, Bool.and_eq_true, Option.isNone_iff_eq_none, scan, decide_eq_true_eq]
  refine and_congr_right fun f => ?_
  have kept : (EarlyRefusal.scan id s.ren s.pending).kept.filter
      (fun r => r.source != r.target) = required s := by
    simpa only [map_id] using EarlyRefusal.required_kept id (scan.mpr f)
  have ns : p.ren.length = p.src.length := by simpa [names] using p.sources.length_eq
  have nt : p.ren.length = p.tgt.length := by simpa [names] using p.targets.length_eq
  have same := atom_count ⟨_, _, _, witness h f⟩
  simp only [atoms_append, (provider_cost _ _).2.1] at same
  rw [kept]
  unfold room
  omega

namespace Examples

private def twice (x y : String) : Block :=
  ⟨[⟨"cc", [.reference x, .reference x]⟩], [⟨"cc", [.reference y, .reference y]⟩],
   [⟨"cc", "cc"⟩], by simp, .refl _, .refl _⟩

private def threshold (x y : String) (n : Nat) : Prop :=
  let p := twice x y
  ∀ l : Limits, (∃ (src tgt : Artifact) (ren : List Rename),
    boundedAudit (p.src ++ src) (p.tgt ++ tgt) (p.ren ++ ren) l = true) ↔
      2 ≤ l.declarations ∧ 3 ≤ l.atoms ∧ n ≤ l.bytes

/-- Two occurrences need one provider. The decisive byte total comes
respectively from source, target and map. -/
theorem boundaries : threshold "λ" "b" 8 ∧ threshold "a" "λ" 8 ∧ threshold "a" "b" 6 := by
  have rule (x y : String) (h : summarize (twice x y) =
      some ⟨[⟨"cc", "cc"⟩], [⟨x, y⟩, ⟨x, y⟩]⟩) := bounded_completion_iff h
  unfold threshold
  simp only [rule "λ" "b" (by decide), rule "a" "λ" (by decide), rule "a" "b" (by decide)]
  simp [feasible, room, twice, atoms, ← Nat.max_le]
  exact ⟨fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl⟩

end Examples
end Merci.Correspondence.Completion

#print axioms Merci.Correspondence.Completion.provider_cost
#print axioms Merci.Correspondence.Completion.minimal
#print axioms Merci.Correspondence.Completion.bounded_completion_iff
#print axioms Merci.Correspondence.Completion.preflight_iff
#print axioms Merci.Correspondence.Completion.Examples.boundaries
