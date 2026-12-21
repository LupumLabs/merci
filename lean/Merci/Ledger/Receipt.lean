/-!
# Verification receipt disposition soundness

Formal model of the `merci.verify.receipt.v1` disposition producer
(`src/bin/merci/receipt.rs`) and admission check (`src/ledger.rs::admit_receipt`).

Every theorem here is proved purely in Lean 4 core with zero external
dependencies and zero extra axioms.
-/

namespace Merci.Ledger.Receipt

/-- Disposition of one verification step in `merci.verify.receipt.v1`. -/
inductive StepOutcome where
  | executed
  | failed
  | skipped
  | blocked
  deriving DecidableEq, Repr

/-- Top-level verification receipt disposition. -/
inductive Disposition where
  | passed
  | failed
  | incomplete
  deriving DecidableEq, Repr

/-- Disposition-relevant projection of a `merci.verify.receipt.v1` document. -/
structure ReceiptSpec where
  skipLean : Bool
  skipCacheGet : Bool
  result : Disposition
  steps : List StepOutcome
  deriving DecidableEq, Repr

/-- Producer disposition selection, modeling `src/bin/merci/receipt.rs`. -/
def produceDisposition
    (checkOk : Bool)
    (skipLean : Bool)
    (skipCacheGet : Bool)
    (steps : List StepOutcome) : Disposition :=
  if !checkOk then
    .failed
  else if skipLean || skipCacheGet || steps.any (· != .executed) then
    .incomplete
  else
    .passed

/-- Ledger receipt admission predicate, modeling `src/ledger.rs::admit_receipt`. -/
def admitDisposition (r : ReceiptSpec) : Bool :=
  if r.steps.isEmpty then
    false
  else
    let hasFailed := r.steps.any (· == .failed)
    let hasBlocked := r.steps.any (· == .blocked)
    let hasSkipped := r.steps.any (· == .skipped)
    if hasSkipped && !r.skipLean then
      false
    else
      match r.result with
      | .passed =>
          !r.skipLean && !r.skipCacheGet && !hasFailed && !hasBlocked && !hasSkipped
      | .incomplete =>
          !hasFailed && !hasBlocked && (r.skipLean || r.skipCacheGet || hasSkipped)
      | .failed =>
          hasFailed || hasBlocked || hasSkipped

private theorem any_eq_true_iff {α : Type} (p : α → Bool) (xs : List α) :
    xs.any p = true ↔ ∃ x ∈ xs, p x = true := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
      simp [ih]

private theorem any_eq_false_iff {α : Type} (p : α → Bool) (xs : List α) :
    xs.any p = false ↔ ∀ x ∈ xs, p x = false := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
      simp [ih]

private theorem no_member_of_not_head_tail {α : Type} {x a : α} {xs : List α}
    (h : ¬a = x ∧ ∀ y ∈ xs, ¬y = x) :
    ∀ s ∈ a :: xs, s ≠ x := by
  intro s hs
  simp only [List.mem_cons] at hs
  rcases hs with rfl | hTail
  · exact h.1
  · exact h.2 s hTail

private theorem any_non_executed_of_all_executed
    (steps : List StepOutcome)
    (hAll : ∀ s ∈ steps, s = .executed) :
    steps.any (· == .failed) = false ∧
      steps.any (· == .blocked) = false ∧
      steps.any (· == .skipped) = false := by
  refine ⟨?_, ?_, ?_⟩
  · rw [any_eq_false_iff]
    intro s hs
    rw [hAll s hs]
    rfl
  · rw [any_eq_false_iff]
    intro s hs
    rw [hAll s hs]
    rfl
  · rw [any_eq_false_iff]
    intro s hs
    rw [hAll s hs]
    rfl

/-- A `passed` receipt is admitted if and only if its trace is non-empty, both
skip flags are false, and every recorded step executed cleanly. -/
theorem admit_passed_iff (r : ReceiptSpec) (hRes : r.result = .passed) :
    admitDisposition r = true ↔
      r.steps ≠ [] ∧ r.skipLean = false ∧ r.skipCacheGet = false ∧
        ∀ s ∈ r.steps, s = .executed := by
  unfold admitDisposition
  rw [hRes]
  cases hSteps : r.steps with
  | nil =>
      simp
  | cons head tail =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, ne_eq, reduceCtorEq,
        not_false_eq_true, true_and]
      constructor
      · intro hAdmit
        cases hSkip : (head :: tail).any (· == .skipped) with
        | true =>
            cases hSL : r.skipLean <;> simp [hSkip, hSL] at hAdmit
        | false =>
            simp [hSkip] at hAdmit
            rcases hAdmit with ⟨⟨⟨hSL, hSC⟩, hF⟩, hB⟩
            have hNoF := no_member_of_not_head_tail hF
            have hNoB := no_member_of_not_head_tail hB
            rw [any_eq_false_iff] at hSkip
            refine ⟨hSL, hSC, ?_⟩
            intro s hs
            cases s with
            | executed => rfl
            | failed => exact absurd rfl (hNoF .failed hs)
            | blocked => exact absurd rfl (hNoB .blocked hs)
            | skipped =>
                have := hSkip .skipped hs
                simp at this
      · rintro ⟨hSL, hSC, hAll⟩
        obtain ⟨hF, hB, hS⟩ := any_non_executed_of_all_executed (head :: tail) hAll
        simp [hSL, hSC, hF, hB, hS]

/-- Every admitted `incomplete` receipt contains no failed or blocked steps and
has at least one skip flag enabled. -/
theorem admit_incomplete_no_failure_or_block
    (r : ReceiptSpec)
    (hRes : r.result = .incomplete)
    (hAdmit : admitDisposition r = true) :
    r.steps ≠ [] ∧
      (r.skipLean = true ∨ r.skipCacheGet = true) ∧
      ∀ s ∈ r.steps, s = .executed ∨ s = .skipped := by
  unfold admitDisposition at hAdmit
  rw [hRes] at hAdmit
  cases hSteps : r.steps with
  | nil =>
      simp [hSteps] at hAdmit
  | cons head tail =>
      simp only [hSteps, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hAdmit
      cases hHasSkipped : (head :: tail).any (· == .skipped) with
      | true =>
          cases hSL : r.skipLean with
          | false =>
              simp [hHasSkipped, hSL] at hAdmit
          | true =>
              simp [hHasSkipped, hSL] at hAdmit
              rcases hAdmit with ⟨hF, hB⟩
              have hNoF := no_member_of_not_head_tail hF
              have hNoB := no_member_of_not_head_tail hB
              refine ⟨by simp, Or.inl rfl, ?_⟩
              intro s hs
              cases s with
              | executed => exact Or.inl rfl
              | skipped => exact Or.inr rfl
              | failed => exact absurd rfl (hNoF .failed hs)
              | blocked => exact absurd rfl (hNoB .blocked hs)
      | false =>
          simp [hHasSkipped] at hAdmit
          rcases hAdmit with ⟨⟨hF, hB⟩, hFlag⟩
          have hNoF := no_member_of_not_head_tail hF
          have hNoB := no_member_of_not_head_tail hB
          refine ⟨by simp, hFlag, ?_⟩
          intro s hs
          cases s with
          | executed => exact Or.inl rfl
          | skipped => exact Or.inr rfl
          | failed => exact absurd rfl (hNoF .failed hs)
          | blocked => exact absurd rfl (hNoB .blocked hs)

/-- Every admitted `failed` receipt contains at least one non-executed step, and
any skipped step implies `skipLean = true`. -/
theorem admit_failed_not_all_executed
    (r : ReceiptSpec)
    (hRes : r.result = .failed)
    (hAdmit : admitDisposition r = true) :
    (∃ s ∈ r.steps, s ≠ .executed) ∧
      ((∃ s ∈ r.steps, s = .skipped) → r.skipLean = true) := by
  unfold admitDisposition at hAdmit
  rw [hRes] at hAdmit
  cases hSteps : r.steps with
  | nil =>
      simp [hSteps] at hAdmit
  | cons head tail =>
      simp only [hSteps, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hAdmit
      cases hHasSkipped : (head :: tail).any (· == .skipped) with
      | true =>
          cases hSL : r.skipLean with
          | false =>
              simp [hHasSkipped, hSL] at hAdmit
          | true =>
              rw [any_eq_true_iff] at hHasSkipped
              rcases hHasSkipped with ⟨s, hs, hEq⟩
              have hIsSkip : s = .skipped := by simpa using hEq
              refine ⟨⟨s, hs, by simp [hIsSkip]⟩, fun _ => rfl⟩
      | false =>
          simp [hHasSkipped] at hAdmit
          constructor
          · rcases hAdmit with (rfl | hF) | (rfl | hB)
            · exact ⟨.failed, by simp, by simp⟩
            · exact ⟨.failed, by simp [hF], by simp⟩
            · exact ⟨.blocked, by simp, by simp⟩
            · exact ⟨.blocked, by simp [hB], by simp⟩
          · rintro ⟨s, hs, rfl⟩
            rw [any_eq_false_iff] at hHasSkipped
            have := hHasSkipped .skipped hs
            simp at this

/-- Every non-empty trace produced by a successful verification run (containing
only `executed` and, when `skipLean = true`, `skipped` steps) is admitted by
the ledger under `produceDisposition true`. -/
theorem producer_ok_admitted
    (skipLean skipCacheGet : Bool)
    (steps : List StepOutcome)
    (hNonEmpty : steps ≠ [])
    (hSteps : ∀ s ∈ steps, s = .executed ∨ (s = .skipped ∧ skipLean = true)) :
    admitDisposition
      { skipLean := skipLean
        skipCacheGet := skipCacheGet
        result := produceDisposition true skipLean skipCacheGet steps
        steps := steps } = true := by
  have hF : steps.any (· == .failed) = false := by
    rw [any_eq_false_iff]
    intro s hs
    rcases hSteps s hs with rfl | ⟨rfl, _⟩ <;> rfl
  have hB : steps.any (· == .blocked) = false := by
    rw [any_eq_false_iff]
    intro s hs
    rcases hSteps s hs with rfl | ⟨rfl, _⟩ <;> rfl
  have hGuard : (steps.any (· == .skipped) && !skipLean) = false := by
    cases hS : steps.any (· == .skipped) with
    | false => rfl
    | true =>
        rw [any_eq_true_iff] at hS
        rcases hS with ⟨s, hs, hEq⟩
        have hIsSkip : s = .skipped := by simpa using hEq
        subst hIsSkip
        rcases hSteps .skipped hs with hContra | ⟨_, hSL⟩
        · cases hContra
        · simp [hSL]
  cases hList : steps with
  | nil => exact absurd hList hNonEmpty
  | cons head tail =>
      unfold admitDisposition produceDisposition
      simp only [hList, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Bool.not_true] at hF hB hGuard ⊢
      rw [hGuard]
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hInc : (skipLean || skipCacheGet || (head :: tail).any (· != .executed)) = true
      · simp only [hInc, ↓reduceIte, hF, hB, Bool.not_false, Bool.true_and]
        have hFlag : (skipLean || skipCacheGet || (head :: tail).any (· == .skipped)) = true := by
          rcases Bool.or_eq_true_iff.mp hInc with hFlags | hAnyNe
          · exact Bool.or_eq_true_iff.mpr (Or.inl hFlags)
          · rw [any_eq_true_iff] at hAnyNe
            rcases hAnyNe with ⟨s, hs, hNe⟩
            have hs' : s ∈ steps := by simpa [hList] using hs
            rcases hSteps s hs' with rfl | ⟨rfl, hSL⟩
            · simp at hNe
            · simp [hSL]
        exact hFlag
      · have hFalse : (skipLean || skipCacheGet || (head :: tail).any (· != .executed)) = false :=
          Bool.eq_false_iff.mpr hInc
        simp only [hFalse, Bool.false_eq_true, ↓reduceIte]
        have hFlagsFalse : (skipLean || skipCacheGet) = false := by
          cases h1 : (skipLean || skipCacheGet) with
          | false => rfl
          | true => simp [h1] at hFalse
        have hSL : skipLean = false := by
          cases skipLean <;> simp at hFlagsFalse ⊢
        have hSC : skipCacheGet = false := by
          cases skipCacheGet <;> simp [hSL] at hFlagsFalse ⊢
        have hNoSkip : (head :: tail).any (· == .skipped) = false := by
          rw [any_eq_false_iff]
          intro s hs
          have hs' : s ∈ steps := by simpa [hList] using hs
          rcases hSteps s hs' with rfl | ⟨_, hSLTrue⟩
          · rfl
          · simp [hSL] at hSLTrue
        simp [hSL, hSC, hF, hB, hNoSkip]

/-- Every non-empty trace produced by a failing verification run (containing at
least one non-executed step, with skipped steps gated by `skipLean = true`) is
admitted by the ledger under `produceDisposition false`. -/
theorem producer_err_admitted
    (skipLean skipCacheGet : Bool)
    (steps : List StepOutcome)
    (hNonEmpty : steps ≠ [])
    (hHasNonExec : ∃ s ∈ steps, s ≠ .executed)
    (hSkipGate : ∀ s ∈ steps, s = .skipped → skipLean = true) :
    admitDisposition
      { skipLean := skipLean
        skipCacheGet := skipCacheGet
        result := produceDisposition false skipLean skipCacheGet steps
        steps := steps } = true := by
  have hGuard : (steps.any (· == .skipped) && !skipLean) = false := by
    cases hS : steps.any (· == .skipped) with
    | false => rfl
    | true =>
        rw [any_eq_true_iff] at hS
        rcases hS with ⟨s, hs, hEq⟩
        have hIsSkip : s = .skipped := by simpa using hEq
        subst hIsSkip
        simp [hSkipGate .skipped hs rfl]
  cases hList : steps with
  | nil => exact absurd hList hNonEmpty
  | cons head tail =>
      unfold admitDisposition produceDisposition
      simp only [hList, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hGuard ⊢
      rw [hGuard]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rcases hHasNonExec with ⟨s, hs, hNe⟩
      have hs' : s ∈ head :: tail := by simpa [hList] using hs
      cases s with
      | executed => exact absurd rfl hNe
      | failed =>
          have hF : (head :: tail).any (· == .failed) = true := by
            rw [any_eq_true_iff]
            exact ⟨.failed, hs', rfl⟩
          simp [hF]
      | blocked =>
          have hB : (head :: tail).any (· == .blocked) = true := by
            rw [any_eq_true_iff]
            exact ⟨.blocked, hs', rfl⟩
          simp [hB]
      | skipped =>
          have hS : (head :: tail).any (· == .skipped) = true := by
            rw [any_eq_true_iff]
            exact ⟨.skipped, hs', rfl⟩
          simp [hS]

/-- When neither skip flag is set, `passed`, `failed`, and `incomplete` are
mutually exclusive: at most one disposition is admissible for any trace. -/
theorem disposition_unique_on_non_skipped
    (steps : List StepOutcome)
    (d1 d2 : Disposition)
    (h1 : admitDisposition { skipLean := false, skipCacheGet := false, result := d1, steps := steps } = true)
    (h2 : admitDisposition { skipLean := false, skipCacheGet := false, result := d2, steps := steps } = true) :
    d1 = d2 := by
  cases d1 with
  | incomplete =>
      have hInc := admit_incomplete_no_failure_or_block
        { skipLean := false, skipCacheGet := false, result := .incomplete, steps := steps }
        rfl h1
      simp at hInc
  | passed =>
      have hP := (admit_passed_iff
        { skipLean := false, skipCacheGet := false, result := .passed, steps := steps }
        rfl).mp h1
      cases d2 with
      | passed => rfl
      | incomplete =>
          have hInc := admit_incomplete_no_failure_or_block
            { skipLean := false, skipCacheGet := false, result := .incomplete, steps := steps }
            rfl h2
          simp at hInc
      | failed =>
          have hF := admit_failed_not_all_executed
            { skipLean := false, skipCacheGet := false, result := .failed, steps := steps }
            rfl h2
          rcases hF.1 with ⟨s, hs, hNe⟩
          exact absurd (hP.2.2.2 s hs) hNe
  | failed =>
      have hF := admit_failed_not_all_executed
        { skipLean := false, skipCacheGet := false, result := .failed, steps := steps }
        rfl h1
      cases d2 with
      | failed => rfl
      | incomplete =>
          have hInc := admit_incomplete_no_failure_or_block
            { skipLean := false, skipCacheGet := false, result := .incomplete, steps := steps }
            rfl h2
          simp at hInc
      | passed =>
          have hP := (admit_passed_iff
            { skipLean := false, skipCacheGet := false, result := .passed, steps := steps }
            rfl).mp h2
          rcases hF.1 with ⟨s, hs, hNe⟩
          exact absurd (hP.2.2.2 s hs) hNe

end Merci.Ledger.Receipt
