import Completion

/-!
# Early refusal with the original diagnostic

Preparation records the first occurrence of each distinct viable demand
and a possible final refusal. The refusal is conditional on reaching it.
An earlier demand in the retained list may fail under the whole map.

This concerns the pending pass after all structural and resource checks.
An occurrence may carry arbitrary data, including map and atom indices.
-/
namespace Merci.Correspondence.EarlyRefusal
open List Prefix

variable {α : Type} (pair : α → Rename)

structure Plan (α : Type) where
  kept : List α
  stop : Option α

def scanAux (m seen : List Rename) : List α → Plan α
  | [] => ⟨[], none⟩
  | o :: os =>
    if (pair o).target ∈ m.map Rename.target then ⟨[], some o⟩
    else if pair o ∈ seen then scanAux m seen os
    else if conflict seen (pair o) then ⟨[], some o⟩
    else
      let rest := scanAux m (pair o :: seen) os
      ⟨o :: rest.kept, rest.stop⟩

/-- Seed the scan with the always valid empty identity. A second empty
identity is a duplicate. Every changed pair with an empty endpoint clashes
with this seed. Nonempty identities are still checked at link time. -/
def scan (m : List Rename) (rs : List α) : Plan α :=
  scanAux pair m [⟨"", ""⟩] rs

private def compatible (r : Rename) (rs : List Rename) :=
  ∀ a ∈ rs, r.source = a.source ↔ r.target = a.target

private theorem compatible_iff {r : Rename} {seen : List Rename} (fresh : r ∉ seen) :
    compatible r seen ↔ ¬conflict seen r = true := by
  simp only [compatible, conflict, any_eq_true, Bool.or_eq_true, beq_iff_eq,
    not_exists, not_and]
  constructor
  · intro h a ha same
    have keys := h a ha
    have eq : r = a := by
      cases r
      cases a
      grind
    exact fresh (eq ▸ ha)
  · intro h a ha
    have ne := h a ha
    grind

/-! ## Exact local criterion -/

private def coherent (rs : List Rename) := ∀ r ∈ rs, compatible r rs

private theorem coherent_cons (r : Rename) (rs : List Rename) :
    coherent (r :: rs) ↔ compatible r rs ∧ coherent rs := by
  simp only [coherent, compatible, forall_mem_cons]
  grind

private theorem coherent_congr {xs ys : List Rename} (h : ∀ r, r ∈ xs ↔ r ∈ ys) :
    coherent xs ↔ coherent ys := by
  simp only [coherent, compatible, h]

private theorem scanAux_iff (m : List Rename) (rs : List α) (seen : List Rename)
    (good : coherent seen) :
    (scanAux pair m seen rs).stop = none ↔
      (∀ r ∈ rs.map pair, r.target ∉ m.map Rename.target) ∧
        coherent (seen ++ rs.map pair) := by
  induction rs generalizing seen with
  | nil => simp [scanAux, good]
  | cons o os ih =>
    rw [scanAux, map_cons, forall_mem_cons]
    split
    · rename_i occupied
      simp [occupied]
    · rename_i free
      simp only [free, not_false_eq_true, true_and]
      split
      · rename_i old
        rw [ih seen good]
        exact and_congr_right fun _ => coherent_congr (by
          intro r
          simp only [mem_append, mem_cons]
          grind)
      · rename_i fresh
        split
        · rename_i clash
          simp only [reduceCtorEq, false_iff]
          rintro ⟨_, all⟩
          apply (compatible_iff fresh).mp _ clash
          intro r hr
          exact all (pair o) (by simp) r (mem_append_left _ hr)
        · rename_i clear
          have next := (coherent_cons _ _).mpr ⟨(compatible_iff fresh).mpr clear, good⟩
          rw [ih _ next]
          exact and_congr_right fun _ => coherent_congr (by
            intro r
            simp only [mem_append, mem_cons]
            grind)

/-- The scan leaves no terminal refusal exactly when the original list
satisfies all local completion conditions. -/
theorem no_stop_iff (m : List Rename) (rs : List α) :
    (scan pair m rs).stop = none ↔ Completion.feasible ⟨m, rs.map pair⟩ := by
  rw [scan, scanAux_iff pair m rs _ (by simp [coherent, compatible])]
  rw [singleton_append, coherent_cons]
  simp only [Completion.feasible, coherent, compatible]
  grind

/-- For prepared input, absence of a stop is equivalent to the existence
of a successful suffix, possibly empty. The occurrence list projects to
the pending pairs of the original summary in order. -/
theorem no_stop_iff_completion {p : Obligations.Block} {s : Obligations.Summary}
    (prepared : Obligations.summarize p = some s) {rs : List α}
    (order : rs.map pair = s.pending) :
    (scan pair s.ren rs).stop = none ↔
      ∃ (src tgt : Artifact) (ren : List Rename),
        audit (p.src ++ src) (p.tgt ++ tgt) (p.ren ++ ren) = true := by
  rw [no_stop_iff, order, Completion.completion_iff prepared]

private theorem step (m seen : List Rename) (a : α) :
    (∀ tail, (scanAux pair m seen (a :: tail)).stop = some a) ∨
      ∃ next, ∀ tail, (scanAux pair m seen (a :: tail)).stop =
        (scanAux pair m next tail).stop := by
  by_cases occupied : (pair a).target ∈ m.map Rename.target
  · exact .inl (by simp [scanAux, occupied])
  by_cases old : pair a ∈ seen
  · exact .inr ⟨seen, by simp [scanAux, occupied, old]⟩
  by_cases clash : conflict seen (pair a) = true
  · exact .inl (by simp [scanAux, occupied, old, clash])
  · exact .inr ⟨pair a :: seen, by simp [scanAux, occupied, old, clash]⟩

private theorem scanAux_cut (m : List Rename) (rs : List α) (o : α) (seen : List Rename) :
    (scanAux pair m seen rs).stop = some o ↔
      ∃ before after, rs = before ++ o :: after ∧
        (scanAux pair m seen before).stop = none ∧
        (scanAux pair m seen (before ++ [o])).stop ≠ none := by
  induction rs generalizing seen with
  | nil => simp [scanAux]
  | cons a as ih =>
    rcases step pair m seen a with blocked | ⟨next, pass⟩
    · rw [blocked, Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨[], as, rfl, rfl, by simp [blocked]⟩
      · rintro ⟨_ | ⟨b, bs⟩, after, eq, ok, _⟩
        · exact (cons.inj eq).1
        · obtain ⟨rfl, _⟩ := cons.inj eq
          simp [blocked] at ok
    · rw [pass, ih]
      constructor
      · rintro ⟨before, after, rfl, ok, fail⟩
        exact ⟨a :: before, after, rfl, by rw [pass, ok], by rwa [cons_append, pass]⟩
      · rintro ⟨_ | ⟨b, bs⟩, after, eq, ok, fail⟩
        · obtain ⟨rfl, _⟩ := cons.inj eq
          exact False.elim (fail (pass []))
        · obtain ⟨rfl, tail⟩ := cons.inj eq
          rw [pass] at ok
          rw [cons_append, pass] at fail
          exact ⟨bs, after, tail, ok, fail⟩

/-- Exactly the occurrence that first destroys feasibility is saved.
The prefix includes duplicates and skipped empty identities. -/
theorem first_impossible (m : List Rename) (rs : List α) (o : α) :
    (scan pair m rs).stop = some o ↔
      ∃ before after, rs = before ++ o :: after ∧
        Completion.feasible ⟨m, before.map pair⟩ ∧
        ¬Completion.feasible ⟨m, (before ++ [o]).map pair⟩ := by
  simp only [← no_stop_iff, scan]
  exact scanAux_cut pair m rs o _

/-! ## Providers needed by the retained prefix -/

private theorem scanAux_kept (m : List Rename) (rs : List α) (seen : List Rename)
    (ok : (scanAux pair m seen rs).stop = none) :
    ((scanAux pair m seen rs).kept.map pair).filter (fun r => r.source != r.target) =
      ((rs.map pair).filter fun r => r.source != r.target && decide (r ∉ seen)).eraseDups := by
  induction rs generalizing seen with
  | nil => rfl
  | cons o os ih =>
    revert ok
    rw [scanAux, map_cons, filter_cons]
    split
    · simp
    · split
      · rename_i old
        intro ok
        simp only [old, not_true_eq_false, decide_false, Bool.and_false, Bool.false_eq_true,
          ↓reduceIte]
        exact ih _ ok
      · rename_i fresh
        split
        · simp
        · intro ok
          simp only [map_cons, filter_cons, fresh, not_false_eq_true, decide_true,
            Bool.and_true, ih (pair o :: seen) ok]
          split
          · rw [eraseDups_cons, filter_filter]
            congr 3
            funext a
            rw [Bool.eq_iff_iff]
            simp
            grind
          · congr 2
            funext a
            rw [Bool.eq_iff_iff]
            simp
            grind

/-- The retained changes already give the canonical list of required
providers, once each in order of first use. -/
theorem required_kept {m : List Rename} {rs : List α}
    (ok : (scan pair m rs).stop = none) :
    ((scan pair m rs).kept.map pair).filter (fun r => r.source != r.target) =
      Completion.required ⟨m, rs.map pair⟩ := by
  rw [scan, scanAux_kept pair m rs _ ok, Completion.required]
  congr 2
  funext r
  rw [Bool.eq_iff_iff]
  simp
  grind

/-! ## Preservation of the first pending refusal -/

private theorem scanAux_first {m M : List Rename} (inj : PartialInjection (accepts M))
    (inside : ∀ r ∈ m, accepts M r = true) (rs : List α)
    (outside : ∀ o ∈ rs, (pair o).source ∉ m.map Rename.source)
    (seen : List Rename) (past : ∀ r ∈ seen, accepts M r = true) :
    (firstBad pair (accepts M) (scanAux pair m seen rs).kept).or
      (scanAux pair m seen rs).stop = firstBad pair (accepts M) rs := by
  induction rs generalizing seen with
  | nil => rfl
  | cons o os ih =>
    obtain ⟨external, rest⟩ := forall_mem_cons.mp outside
    rw [scanAux]
    split
    · rename_i occupied
      have fails : accepts M (pair o) = false := by
        rw [← Bool.not_eq_true]
        intro yes
        obtain ⟨a, ha, same⟩ := mem_map.mp occupied
        have eq := (inj a (pair o) (inside a ha) yes).mpr same
        exact external (mem_map.mpr ⟨a, ha, eq⟩)
      simp [firstBad, fails]
    · split
      · rename_i old
        rw [ih rest _ past]
        simp [firstBad, past _ old]
      · rename_i fresh
        split
        · rename_i clash
          have fails : accepts M (pair o) = false := by
            rw [← Bool.not_eq_true]
            intro yes
            apply (compatible_iff fresh).mp _ clash
            exact fun a ha => inj (pair o) a yes (past a ha)
          simp [firstBad, fails]
        · cases answer : accepts M (pair o) with
          | false => simp [firstBad, answer]
          | true =>
            have next : ∀ r ∈ pair o :: seen, accepts M r = true :=
              forall_mem_cons.mpr ⟨answer, past⟩
            simpa [firstBad, answer] using ih rest _ next

/-- Check the retained prefix before reporting the saved refusal. For
every legal extension of the local map, this returns the exact original
occurrence, even if an earlier pair fails in that particular extension. -/
theorem first_refusal {m M : List Rename} (inc : m ⊆ M)
    (ns : (M.map Rename.source).Nodup) (nt : (M.map Rename.target).Nodup)
    (ss : "" ∉ M.map Rename.source) (st : "" ∉ M.map Rename.target)
    (rs : List α) (outside : ∀ o ∈ rs, (pair o).source ∉ m.map Rename.source) :
    (firstBad pair (accepts M) (scan pair m rs).kept).or
      (scan pair m rs).stop = firstBad pair (accepts M) rs := by
  have inside : ∀ r ∈ m, accepts M r = true := by
    intro r hr
    have known : r.source ∈ M.map Rename.source := mem_map_of_mem (inc hr)
    simp [accepts, corresponds, known, lookup_of_mem ns (inc hr)]
  exact scanAux_first pair (partial_injection nt) inside rs outside [⟨"", ""⟩]
    (by simp [-mem_map, accepts, corresponds, ss, st])

/-- Storing just the diagnostic coordinates of the stop suffices. -/
theorem first_diagnostic {β : Type} (coord : α → β) {m M : List Rename} (inc : m ⊆ M)
    (ns : (M.map Rename.source).Nodup) (nt : (M.map Rename.target).Nodup)
    (ss : "" ∉ M.map Rename.source) (st : "" ∉ M.map Rename.target)
    (rs : List α) (outside : ∀ o ∈ rs, (pair o).source ∉ m.map Rename.source) :
    ((firstBad pair (accepts M) (scan pair m rs).kept).map coord).or
      ((scan pair m rs).stop.map coord) = (firstBad pair (accepts M) rs).map coord := by
  rw [← Option.map_or, first_refusal pair inc ns nt ss st rs outside]

private theorem local_kept (m : List Rename) (rs : List α)
    (outside : ∀ o ∈ rs, (pair o).source ∉ m.map Rename.source) (seen : List Rename) :
    firstBad pair (fun r => r.source == r.target) (scanAux pair m seen rs).kept =
      firstBad pair (accepts m) (scanAux pair m seen rs).kept := by
  induction rs generalizing seen with
  | nil => rfl
  | cons o os ih =>
    have next := ih fun a ha => outside a (mem_cons_of_mem _ ha)
    rw [scanAux]
    split
    · rfl
    · rename_i free
      split
      · exact next _
      · split
        · rfl
        · have simple : accepts m (pair o) = ((pair o).source == (pair o).target) := by
            simp [accepts, corresponds, outside o mem_cons_self, free]
          simp only [firstBad, find?_cons, simple] at next ⊢
          rw [next]

/-- A lone fragment needs only equality on its retained pairs. The scan
has already checked that each candidate name is free. -/
theorem standalone (m : List Rename) (ns : (m.map Rename.source).Nodup)
    (nt : (m.map Rename.target).Nodup) (ss : "" ∉ m.map Rename.source)
    (st : "" ∉ m.map Rename.target) (rs : List α)
    (outside : ∀ o ∈ rs, (pair o).source ∉ m.map Rename.source) :
    (firstBad pair (fun r => r.source == r.target) (scan pair m rs).kept).or
      (scan pair m rs).stop = firstBad pair (accepts m) rs := by
  rw [← first_refusal pair (Subset.refl m) ns nt ss st rs outside, scan, local_kept pair m rs outside]

end Merci.Correspondence.EarlyRefusal

#print axioms Merci.Correspondence.EarlyRefusal.no_stop_iff
#print axioms Merci.Correspondence.EarlyRefusal.no_stop_iff_completion
#print axioms Merci.Correspondence.EarlyRefusal.first_impossible
#print axioms Merci.Correspondence.EarlyRefusal.required_kept
#print axioms Merci.Correspondence.EarlyRefusal.first_refusal
#print axioms Merci.Correspondence.EarlyRefusal.first_diagnostic
#print axioms Merci.Correspondence.EarlyRefusal.standalone
