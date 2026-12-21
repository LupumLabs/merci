import Merci.Ledger.Receipt
import Merci.Ledger.Protocol
import Merci.Ledger.Merkle
import Merci.Ledger.Soundness

/-!
# Declarative release-gate policy soundness

Formalizes the executable policy gate in `src/ledger/policy.rs` (`AuditPolicy`,
`evaluate_audit_bundle_policy`, and `evaluate_ledger_policy`) and composes it
with `Merci.Ledger.Soundness.verifyAuditBundle`:

- `evaluatePolicy_sound_passed`: `requirePassed = true` enforces `result = .passed`
  and forbids `skipLean` and `skipCacheGet`.
- `evaluatePolicy_sound_required_steps`: every required `(suite, check)` appears
  in `receipt.steps` with outcome `.executed`, and no duplicate row with the same
  `(suite, check)` has a non-executed outcome.
- `evaluatePolicy_sound_pins`: every configured Git OID pin, manifest digest pin,
  producer allowlist, and host allowlist holds on the admitted receipt.
- `noDuplicateSteps_iff_nodup`: `noDuplicateSteps` holds iff all `(suite, check)`
  keys in the step trace are pairwise distinct.
- `evaluatePolicy_monotone`: tightening a policy (`PolicyTighter`) never admits a
  receipt rejected by the looser policy.
- `verifyAndGateAuditBundle_sound`: end-to-end cryptographic + policy soundness
  composing RFC 9162 inclusion, append-only extension, retroactive immutability,
  disposition admission, and every policy predicate.
- `verifyAndGateAuditBundle_complete`: completeness for any admitted,
  policy-compliant entry in a committed log extending an earlier checkpoint.
- `verifyAndGateAuditBundle_rejects_missing_consistency`: requiring consistency
  without a verified consistency link is always rejected.

Every theorem is proved purely in Lean 4 core with zero external dependencies
and zero extra axioms.
-/

namespace Merci.Ledger.Policy

open Merci.Ledger.Receipt
open Merci.Ledger.Protocol
open Merci.Ledger.Merkle
open Merci.Ledger.Soundness

/-- One named verification trace row (`suite`, `check`, `outcome`). -/
structure NamedStep where
  suite : String
  check : String
  outcome : StepOutcome
  deriving DecidableEq, Repr

/-- Full receipt projection checked by `src/ledger/policy.rs`. -/
structure FullReceipt where
  baseHead : String
  candidateTree : String
  producerSha256 : String
  hostOs : String
  hostArch : String
  manifestSha256 : String
  captureManifestSha256 : String
  skipLean : Bool
  skipCacheGet : Bool
  result : Disposition
  steps : List NamedStep
  deriving DecidableEq, Repr

/-- Forgets step names and metadata to obtain the `ReceiptSpec` disposition model. -/
def FullReceipt.toSpec (r : FullReceipt) : ReceiptSpec where
  skipLean := r.skipLean
  skipCacheGet := r.skipCacheGet
  result := r.result
  steps := r.steps.map (·.outcome)

/-- Allowed `(os, arch)` host platform pair. -/
structure HostSpec where
  os : String
  arch : String
  deriving DecidableEq, Repr

/-- Required `(suite, check)` step pair. -/
structure RequiredStep where
  suite : String
  check : String
  deriving DecidableEq, Repr

/-- Executable model of `merci::ledger::AuditPolicy`. -/
structure AuditPolicy where
  requirePassed : Bool
  requireConsistency : Bool
  forbidDuplicateSteps : Bool
  candidateTree : Option String
  baseHead : Option String
  manifestSha256 : Option String
  captureManifestSha256 : Option String
  allowedProducers : List String
  allowedHosts : List HostSpec
  requiredSteps : List RequiredStep
  deriving DecidableEq, Repr

/-- Matches an optional pinned string against `actual`. -/
def optMatches (expected : Option String) (actual : String) : Bool :=
  match expected with
  | none => true
  | some exp => actual == exp

/-- Checks that no two rows in `steps` share the same `(suite, check)` key. -/
def noDuplicateSteps : List NamedStep → Bool
  | [] => true
  | s :: rest =>
      !(rest.any (fun t => t.suite == s.suite && t.check == s.check)) &&
      noDuplicateSteps rest

/-- Checks that `req` appears in `steps` and every matching row has outcome `.executed`. -/
def stepSatisfied (steps : List NamedStep) (req : RequiredStep) : Bool :=
  steps.any (fun s => s.suite == req.suite && s.check == req.check) &&
  steps.all (fun s => !(s.suite == req.suite && s.check == req.check) || s.outcome == .executed)

/-- Executable policy evaluator matching `src/ledger/policy.rs::evaluate_receipt_fields`. -/
def evaluatePolicy (policy : AuditPolicy) (r : FullReceipt) (consistencyVerified : Bool) : Bool :=
  (!policy.requirePassed || (r.result == .passed && !r.skipLean && !r.skipCacheGet)) &&
  (!policy.requireConsistency || consistencyVerified) &&
  optMatches policy.candidateTree r.candidateTree &&
  optMatches policy.baseHead r.baseHead &&
  optMatches policy.manifestSha256 r.manifestSha256 &&
  optMatches policy.captureManifestSha256 r.captureManifestSha256 &&
  (policy.allowedProducers.isEmpty || policy.allowedProducers.any (fun p => p == r.producerSha256)) &&
  (policy.allowedHosts.isEmpty || policy.allowedHosts.any (fun h => h.os == r.hostOs && h.arch == r.hostArch)) &&
  (!policy.forbidDuplicateSteps || noDuplicateSteps r.steps) &&
  policy.requiredSteps.all (stepSatisfied r.steps)

/-- Partial order expressing that `tight` imposes every constraint of `loose`
(and possibly stricter constraints). -/
def OptionTighter (loose tight : Option String) : Prop :=
  ∀ s, loose = some s → tight = some s

def AllowlistTighter {α : Type} (loose tight : List α) : Prop :=
  loose ≠ [] → tight ≠ [] ∧ ∀ x, x ∈ tight → x ∈ loose

structure PolicyTighter (loose tight : AuditPolicy) : Prop where
  requirePassed : loose.requirePassed = true → tight.requirePassed = true
  requireConsistency : loose.requireConsistency = true → tight.requireConsistency = true
  forbidDuplicateSteps : loose.forbidDuplicateSteps = true → tight.forbidDuplicateSteps = true
  candidateTree : OptionTighter loose.candidateTree tight.candidateTree
  baseHead : OptionTighter loose.baseHead tight.baseHead
  manifestSha256 : OptionTighter loose.manifestSha256 tight.manifestSha256
  captureManifestSha256 : OptionTighter loose.captureManifestSha256 tight.captureManifestSha256
  allowedProducers : AllowlistTighter loose.allowedProducers tight.allowedProducers
  allowedHosts : AllowlistTighter loose.allowedHosts tight.allowedHosts
  requiredSteps : ∀ req, req ∈ loose.requiredSteps → req ∈ tight.requiredSteps

/-- Executable end-to-end offline audit bundle + policy verifier matching
`src/ledger/policy.rs::evaluate_audit_bundle_policy`. -/
def verifyAndGateAuditBundle {D : Type} [BEq D] (H : HashAlg D)
    (policy : AuditPolicy) (r : FullReceipt) (leaf : D) (idx curSize : Nat)
    (curRoot : D) (incProof : List D) (earlierSize : Nat) (earlierRoot : D)
    (conProof : Option (List D)) (pinEarlier : Bool) : Bool :=
  if pinEarlier then
    verifyAuditBundle H r.toSpec leaf idx curSize curRoot incProof earlierSize earlierRoot conProof &&
    evaluatePolicy policy r true
  else
    admitDisposition r.toSpec &&
    verifyInclusionBits H leaf idx curSize curRoot incProof &&
    match conProof with
    | some cp =>
        verifyConsistencyBits H earlierSize curSize earlierRoot curRoot cp &&
        evaluatePolicy policy r true
    | none =>
        evaluatePolicy policy r false

theorem noDuplicateSteps_iff_nodup (steps : List NamedStep) :
    noDuplicateSteps steps = true ↔
      (steps.map (fun s => (s.suite, s.check))).Nodup := by
  induction steps with
  | nil =>
      simp [noDuplicateSteps]
  | cons s rest ih =>
      simp only [noDuplicateSteps, List.map_cons, List.nodup_cons, Bool.and_eq_true,
        Bool.not_eq_true', ih]
      constructor
      · rintro ⟨hNone, hRest⟩
        refine ⟨?_, hRest⟩
        intro hMem
        rcases List.mem_map.mp hMem with ⟨t, htMem, htEq⟩
        injection htEq with hS hC
        have hAny : rest.any (fun t => t.suite == s.suite && t.check == s.check) = true :=
          List.any_eq_true.mpr ⟨t, htMem, by simp [hS, hC]⟩
        rw [hNone] at hAny
        cases hAny
      · rintro ⟨hNotMem, hRest⟩
        refine ⟨?_, hRest⟩
        cases hAny : rest.any (fun t => t.suite == s.suite && t.check == s.check) with
        | false => rfl
        | true =>
            rcases List.any_eq_true.mp hAny with ⟨t, htMem, htEq⟩
            simp only [Bool.and_eq_true, beq_iff_eq] at htEq
            have hIn : (s.suite, s.check) ∈ rest.map (fun u => (u.suite, u.check)) :=
              List.mem_map.mpr ⟨t, htMem, by simp [htEq.1, htEq.2]⟩
            exact False.elim (hNotMem hIn)

/-- Policy `requirePassed = true` soundness: any admitted receipt has
`result = .passed`, `skipLean = false`, and `skipCacheGet = false`. -/
theorem evaluatePolicy_sound_passed
    (policy : AuditPolicy) (r : FullReceipt) (con : Bool)
    (hReq : policy.requirePassed = true)
    (hEval : evaluatePolicy policy r con = true) :
    r.result = .passed ∧ r.skipLean = false ∧ r.skipCacheGet = false := by
  unfold evaluatePolicy at hEval
  simp only [hReq, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq,
    Bool.not_eq_true'] at hEval
  exact ⟨hEval.1.1.1.1.1.1.1.1.1.1.1, hEval.1.1.1.1.1.1.1.1.1.1.2, hEval.1.1.1.1.1.1.1.1.1.2⟩

/-- Policy `requiredSteps` soundness: every required `(suite, check)` appears in
`r.steps` with outcome `.executed`, and no duplicate row with the same
`(suite, check)` has a non-executed outcome. -/
theorem evaluatePolicy_sound_required_steps
    (policy : AuditPolicy) (r : FullReceipt) (con : Bool)
    (hEval : evaluatePolicy policy r con = true) :
    ∀ req ∈ policy.requiredSteps,
      (∃ s ∈ r.steps, s.suite = req.suite ∧ s.check = req.check ∧ s.outcome = .executed) ∧
      (∀ s ∈ r.steps, s.suite = req.suite → s.check = req.check → s.outcome = .executed) := by
  unfold evaluatePolicy at hEval
  simp only [Bool.and_eq_true] at hEval
  have hAllReq : policy.requiredSteps.all (stepSatisfied r.steps) = true := hEval.2
  intro req hReqMem
  have hSat : stepSatisfied r.steps req = true := (List.all_eq_true.mp hAllReq) req hReqMem
  unfold stepSatisfied at hSat
  simp only [Bool.and_eq_true] at hSat
  rcases hSat with ⟨hAny, hAll⟩
  have hAllExec : ∀ s ∈ r.steps, s.suite = req.suite → s.check = req.check → s.outcome = .executed := by
    intro s hsMem hS hC
    have hRow := (List.all_eq_true.mp hAll) s hsMem
    simp only [hS, hC, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or,
      beq_iff_eq] at hRow
    exact hRow
  rcases List.any_eq_true.mp hAny with ⟨s, hsMem, hsMatch⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at hsMatch
  exact ⟨⟨s, hsMem, hsMatch.1, hsMatch.2, hAllExec s hsMem hsMatch.1 hsMatch.2⟩, hAllExec⟩

/-- Policy pin and allowlist soundness: every configured pin and non-empty
allowlist holds on an admitted receipt. -/
theorem evaluatePolicy_sound_pins
    (policy : AuditPolicy) (r : FullReceipt) (con : Bool)
    (hEval : evaluatePolicy policy r con = true) :
    (∀ t, policy.candidateTree = some t → r.candidateTree = t) ∧
    (∀ b, policy.baseHead = some b → r.baseHead = b) ∧
    (∀ m, policy.manifestSha256 = some m → r.manifestSha256 = m) ∧
    (∀ c, policy.captureManifestSha256 = some c → r.captureManifestSha256 = c) ∧
    (policy.allowedProducers ≠ [] → r.producerSha256 ∈ policy.allowedProducers) ∧
    (policy.allowedHosts ≠ [] → ⟨r.hostOs, r.hostArch⟩ ∈ policy.allowedHosts) := by
  unfold evaluatePolicy at hEval
  simp only [Bool.and_eq_true] at hEval
  rcases hEval with ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hTree⟩, hBase⟩, hMan⟩, hCap⟩, hProd⟩, hHost⟩, _⟩, _⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t hEq; rw [hEq] at hTree; simpa [optMatches] using hTree
  · intro b hEq; rw [hEq] at hBase; simpa [optMatches] using hBase
  · intro m hEq; rw [hEq] at hMan; simpa [optMatches] using hMan
  · intro c hEq; rw [hEq] at hCap; simpa [optMatches] using hCap
  · intro hNe
    have hNotEmpty : policy.allowedProducers.isEmpty = false := by
      cases h : policy.allowedProducers with
      | nil => exact False.elim (hNe h)
      | cons _ _ => rfl
    rw [hNotEmpty, Bool.false_or] at hProd
    rcases List.any_eq_true.mp hProd with ⟨p, hpMem, hpEq⟩
    simp only [beq_iff_eq] at hpEq
    simpa [hpEq] using hpMem
  · intro hNe
    have hNotEmpty : policy.allowedHosts.isEmpty = false := by
      cases h : policy.allowedHosts with
      | nil => exact False.elim (hNe h)
      | cons _ _ => rfl
    rw [hNotEmpty, Bool.false_or] at hHost
    rcases List.any_eq_true.mp hHost with ⟨h, hhMem, hhEq⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hhEq
    cases h with
    | mk os arch =>
        simp only at hhEq
        rcases hhEq with ⟨rfl, rfl⟩
        exact hhMem

private theorem optMatches_monotone {loose tight : Option String} {actual : String}
    (hT : OptionTighter loose tight) (hOk : optMatches tight actual = true) :
    optMatches loose actual = true := by
  cases loose with
  | none => rfl
  | some exp =>
      have hEq : tight = some exp := hT exp rfl
      rw [hEq] at hOk
      exact hOk

/-- Monotonicity of assurance policies: tightening any combination of policy
constraints never admits a receipt rejected by the looser policy. -/
theorem evaluatePolicy_monotone
    (loose tight : AuditPolicy) (r : FullReceipt) (con : Bool)
    (hTighter : PolicyTighter loose tight)
    (hOk : evaluatePolicy tight r con = true) :
    evaluatePolicy loose r con = true := by
  unfold evaluatePolicy at hOk ⊢
  simp only [Bool.and_eq_true] at hOk ⊢
  rcases hOk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hPass, hCon⟩, hTree⟩, hBase⟩, hMan⟩, hCap⟩, hProd⟩, hHost⟩, hDup⟩, hSteps⟩
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · cases hL : loose.requirePassed with
    | false => simp
    | true =>
        have hT := hTighter.requirePassed hL
        rw [hT] at hPass
        exact hPass
  · cases hL : loose.requireConsistency with
    | false => simp
    | true =>
        have hT := hTighter.requireConsistency hL
        rw [hT] at hCon
        exact hCon
  · exact optMatches_monotone hTighter.candidateTree hTree
  · exact optMatches_monotone hTighter.baseHead hBase
  · exact optMatches_monotone hTighter.manifestSha256 hMan
  · exact optMatches_monotone hTighter.captureManifestSha256 hCap
  · cases hL : loose.allowedProducers with
    | nil => simp
    | cons _ _ =>
        have hNe : loose.allowedProducers ≠ [] := by simp [hL]
        obtain ⟨hTNe, hSub⟩ := hTighter.allowedProducers hNe
        have hTEmpty : tight.allowedProducers.isEmpty = false := by
          cases hT : tight.allowedProducers with
          | nil => exact False.elim (hTNe hT)
          | cons _ _ => rfl
        rw [hTEmpty, Bool.false_or] at hProd
        rcases List.any_eq_true.mp hProd with ⟨p, hpMem, hpEq⟩
        have hpLoose : p ∈ loose.allowedProducers := hSub p hpMem
        rw [hL] at hpLoose
        simp only [List.isEmpty_cons, Bool.false_or]
        exact List.any_eq_true.mpr ⟨p, hpLoose, hpEq⟩
  · cases hL : loose.allowedHosts with
    | nil => simp
    | cons _ _ =>
        have hNe : loose.allowedHosts ≠ [] := by simp [hL]
        obtain ⟨hTNe, hSub⟩ := hTighter.allowedHosts hNe
        have hTEmpty : tight.allowedHosts.isEmpty = false := by
          cases hT : tight.allowedHosts with
          | nil => exact False.elim (hTNe hT)
          | cons _ _ => rfl
        rw [hTEmpty, Bool.false_or] at hHost
        rcases List.any_eq_true.mp hHost with ⟨h, hhMem, hhEq⟩
        have hhLoose : h ∈ loose.allowedHosts := hSub h hhMem
        rw [hL] at hhLoose
        simp only [List.isEmpty_cons, Bool.false_or]
        exact List.any_eq_true.mpr ⟨h, hhLoose, hhEq⟩
  · cases hL : loose.forbidDuplicateSteps with
    | false => simp
    | true =>
        have hT := hTighter.forbidDuplicateSteps hL
        rw [hT] at hDup
        exact hDup
  · refine List.all_eq_true.mpr ?_
    intro req hReqLoose
    exact (List.all_eq_true.mp hSteps) req (hTighter.requiredSteps req hReqLoose)

/-- Requiring consistency rejects unpinned bundles without a consistency proof. -/
theorem verifyAndGateAuditBundle_rejects_missing_consistency {D : Type} [BEq D]
    (H : HashAlg D) (policy : AuditPolicy) (r : FullReceipt) (leaf : D)
    (idx curSize : Nat) (curRoot : D) (incProof : List D)
    (earlierSize : Nat) (earlierRoot : D)
    (hReq : policy.requireConsistency = true) :
    verifyAndGateAuditBundle H policy r leaf idx curSize curRoot incProof
      earlierSize earlierRoot none false = false := by
  unfold verifyAndGateAuditBundle evaluatePolicy
  simp [hReq]

private theorem list_map_inj {α β : Type} {f : α → β}
    (hf : ∀ {x y}, f x = f y → x = y) :
    ∀ {xs ys : List α}, xs.map f = ys.map f → xs = ys := by
  intro xs
  induction xs with
  | nil =>
      intro ys h
      cases ys with
      | nil => rfl
      | cons _ _ => cases h
  | cons a as ih =>
      intro ys h
      cases ys with
      | nil => cases h
      | cons b bs =>
          injection h with hHead hTail
          rw [hf hHead, ih hTail]

/-- End-to-end cryptographic + policy soundness for pinned audit bundles:
acceptance by `verifyAndGateAuditBundle` proves receipt admission, exact leaf
inclusion at `curLog[idx]`, append-only extension `Extends earlierLog curLog`,
retroactive immutability, full policy satisfaction, and (when `requirePassed` is
set) that every step in the receipt trace executed cleanly. -/
theorem verifyAndGateAuditBundle_sound {Id D : Type} [BEq D] [LawfulBEq D]
    (H : HashAlg D)
    (leafHash : Entry Id FullReceipt → D)
    (hCF : CollisionFree H (fun d => ∃ e, leafHash e = d))
    (hLeafInj : ∀ {e1 e2}, leafHash e1 = leafHash e2 → e1 = e2)
    (policy : AuditPolicy)
    (earlierLog curLog : Log Id FullReceipt)
    (entry : Entry Id FullReceipt) (idx : Nat)
    (incProof : List D) (conProof : Option (List D))
    (hVer : verifyAndGateAuditBundle H policy entry.payload (leafHash entry) idx curLog.length
      (merkleHash H (curLog.map leafHash)) incProof
      earlierLog.length (merkleHash H (earlierLog.map leafHash)) conProof true = true) :
    ∃ hIdx : idx < curLog.length,
      admitDisposition entry.payload.toSpec = true ∧
      entry = curLog[idx]'hIdx ∧
      Extends earlierLog curLog ∧
      (∀ hEarly : idx < earlierLog.length, earlierLog[idx]'hEarly = entry) ∧
      evaluatePolicy policy entry.payload true = true ∧
      (policy.requirePassed = true →
        entry.payload.steps ≠ [] ∧
        entry.payload.skipLean = false ∧
        entry.payload.skipCacheGet = false ∧
        ∀ s ∈ entry.payload.steps, s.outcome = .executed) := by
  unfold verifyAndGateAuditBundle at hVer
  simp only [↓reduceIte, Bool.and_eq_true] at hVer
  rcases hVer with ⟨hBundle, hPol⟩
  unfold verifyAuditBundle at hBundle
  simp only [Bool.and_eq_true] at hBundle
  rcases hBundle with ⟨⟨hAdmit, hInc⟩, hCon⟩
  have hIdx : idx < curLog.length := by
    unfold verifyInclusionBits at hInc
    by_cases hBad : curLog.length = 0 ∨ curLog.length ≤ idx
    · rcases hBad with h0 | hGe
      · simp [h0] at hInc
      · have hCond : (curLog.length == 0 || decide (idx ≥ curLog.length)) = true := by
          have : decide (idx ≥ curLog.length) = true := by simp [hGe]
          simp [this]
        rw [hCond] at hInc
        simp at hInc
    · omega
  have hIdxMap : idx < (curLog.map leafHash).length := by simpa using hIdx
  have hLeafEq : leafHash entry = (curLog.map leafHash)[idx]'hIdxMap :=
    verifyInclusionBits_sound H (fun d => ∃ e, leafHash e = d) hCF
      (curLog.map leafHash) (leafHash entry) idx incProof hIdxMap (by simpa using hInc)
  rw [List.getElem_map] at hLeafEq
  have hEntryEq : entry = curLog[idx]'hIdx := hLeafInj hLeafEq
  have hExt : Extends earlierLog curLog := by
    cases conProof with
    | some cp =>
        exact verifyConsistencyBits_sound_extends H leafHash hCF hLeafInj earlierLog curLog cp hCon
    | none =>
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hCon
        rcases hCon with ⟨hLen0, _⟩ | ⟨_, hRootEq⟩
        · have hNil : earlierLog = [] := List.eq_nil_of_length_eq_zero hLen0
          subst hNil
          exact ⟨curLog, by simp⟩
        · have hMapEq2 : earlierLog.map leafHash = curLog.map leafHash :=
            merkleHash_injective H (fun d => ∃ e, leafHash e = d) hCF
              (earlierLog.map leafHash) (curLog.map leafHash)
              (by intro d hd; rcases List.mem_map.mp hd with ⟨e, _, rfl⟩; exact ⟨e, rfl⟩)
              (by intro d hd; rcases List.mem_map.mp hd with ⟨e, _, rfl⟩; exact ⟨e, rfl⟩)
              hRootEq
          have hLogEq : earlierLog = curLog := list_map_inj hLeafInj hMapEq2
          subst hLogEq
          exact extends_refl earlierLog
  refine ⟨hIdx, hAdmit, hEntryEq, hExt, ?_, hPol, ?_⟩
  · intro hEarly
    rcases hExt with ⟨suffix, hCurEq⟩
    have hElem : curLog[idx]'hIdx = earlierLog[idx]'hEarly := by
      subst hCurEq
      exact List.getElem_append_left hEarly
    rw [← hElem, ← hEntryEq]
  · intro hReqPass
    obtain ⟨hResPass, hNoLean, hNoCache⟩ := evaluatePolicy_sound_passed policy entry.payload true hReqPass hPol
    have hSpecPass : entry.payload.toSpec.result = .passed := hResPass
    obtain ⟨hStepsNe, _, _, hAllSpec⟩ := (admit_passed_iff entry.payload.toSpec hSpecPass).mp hAdmit
    refine ⟨?_, hNoLean, hNoCache, ?_⟩
    · intro hNil
      apply hStepsNe
      simp [FullReceipt.toSpec, hNil]
    · intro s hsMem
      have hInMap : s.outcome ∈ entry.payload.toSpec.steps :=
        List.mem_map.mpr ⟨s, hsMem, rfl⟩
      exact hAllSpec s.outcome hInMap

/-- End-to-end completeness for pinned policy-gated audit bundles. -/
theorem verifyAndGateAuditBundle_complete {Id D : Type} [BEq D] [LawfulBEq D]
    (H : HashAlg D)
    (leafHash : Entry Id FullReceipt → D)
    (policy : AuditPolicy)
    (earlierLog curLog : Log Id FullReceipt)
    (hExt : Extends earlierLog curLog)
    (idx : Nat) (hIdx : idx < curLog.length)
    (hAdmit : admitDisposition (curLog[idx]'hIdx).payload.toSpec = true)
    (hPol : evaluatePolicy policy (curLog[idx]'hIdx).payload true = true) :
    let entry := curLog[idx]'hIdx
    let incProof := inclusionPath H (curLog.map leafHash) idx
    let conProof : Option (List D) :=
      if earlierLog.length = 0 ∨ earlierLog.length = curLog.length then
        none
      else
        some (subproof H (curLog.map leafHash) earlierLog.length true)
    verifyAndGateAuditBundle H policy entry.payload (leafHash entry) idx curLog.length
      (merkleHash H (curLog.map leafHash)) incProof
      earlierLog.length (merkleHash H (earlierLog.map leafHash)) conProof true = true := by
  have hIdxMap : idx < (curLog.map leafHash).length := by simpa using hIdx
  have hInc : verifyInclusionBits H (leafHash (curLog[idx]'hIdx)) idx curLog.length
      (merkleHash H (curLog.map leafHash)) (inclusionPath H (curLog.map leafHash) idx) = true := by
    have hCom := verifyInclusionBits_complete H (curLog.map leafHash) idx hIdxMap
    simpa [List.getElem_map] using hCom
  unfold verifyAndGateAuditBundle verifyAuditBundle
  simp only [↓reduceIte, hAdmit, hInc, hPol, Bool.and_self, Bool.true_and, Bool.and_true]
  by_cases hTriv : earlierLog.length = 0 ∨ earlierLog.length = curLog.length
  · simp only [hTriv, ↓reduceIte]
    rcases hTriv with h0 | hEqLen
    · have hNil : earlierLog = [] := List.eq_nil_of_length_eq_zero h0
      subst hNil
      simp
    · have hLogEq : curLog = earlierLog := extends_eq_of_length_eq hExt hEqLen.symm
      subst hLogEq
      simp
  · simp only [hTriv, ↓reduceIte]
    have hLe : earlierLog.length ≤ curLog.length := extends_length_le hExt
    have hPos : 0 < earlierLog.length := by omega
    have hLt : earlierLog.length < curLog.length := by omega
    rcases hExt with ⟨suffix, hCurEq⟩
    have hMapTake : (curLog.map leafHash).take earlierLog.length = earlierLog.map leafHash := by
      rw [hCurEq, List.map_append, List.take_left' (by simp)]
    have hCon := verifyConsistencyBits_complete H (curLog.map leafHash)
      earlierLog.length hPos (by simpa using hLt)
    rw [List.length_map, hMapTake] at hCon
    exact hCon

end Merci.Ledger.Policy
