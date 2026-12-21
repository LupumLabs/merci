import Merci.Ledger.Receipt
import Merci.Ledger.Protocol
import Merci.Ledger.Merkle
import Merci.Ledger.Soundness
import Merci.Ledger.Policy

/-!
# Multi-receipt composite release quorum soundness

Formalizes the executable multi-receipt quorum verifier in
`src/ledger/quorum.rs` (`QuorumPolicy`, `QuorumBundle`, and
`evaluate_quorum_bundle_policy`) and composes it with `Merci.Ledger.Merkle`
and `Merci.Ledger.Policy`:

- `verifyQuorumBundle_sound_all_obligations`: acceptance under a pinned earlier
  checkpoint proves append-only extension `Extends earlierLog curLog`, and that
  every required obligation is witnessed by an admitted, committed entry
  `curLog[w.idx]` with retroactive immutability, uniform `candidateTree`, and
  full per-obligation `evaluatePolicy` satisfaction.
- `verifyQuorumBundle_sound_distinct_runs`: when `requireDistinctRuns = true`,
  matched obligation witnesses carry pairwise distinct `runId`s.
- `verifyQuorumBundle_sound_uniform_subject`: all matched witnesses share the
  exact same `candidateTree`, plus uniform `baseHead` when
  `requireSameBaseHead = true` and uniform `manifestSha256` when
  `requireSameManifest = true`.
- `verifyQuorumBundle_rejects_duplicate_run`: reusing one `runId` across two
  obligations is rejected whenever `requireDistinctRuns = true`.
- `verifyQuorumBundle_monotone_tighten`: tightening quorum flags, pins, or
  obligations (`QuorumPolicyTighter`) never admits a bundle rejected by the
  looser policy.
- `verifyQuorumBundle_complete`: completeness for any valid committed witness
  assignment in `curLog` extending `earlierLog`.

Every theorem is proved purely in Lean 4 core with zero external dependencies
and zero extra axioms.
-/

namespace Merci.Ledger.Quorum

open Merci.Ledger.Receipt
open Merci.Ledger.Protocol
open Merci.Ledger.Merkle
open Merci.Ledger.Soundness
open Merci.Ledger.Policy

/-- One named receipt obligation inside a `QuorumPolicy`. -/
structure QuorumObligation where
  id : String
  policy : AuditPolicy
  deriving DecidableEq, Repr

/-- Executable model of `merci::ledger::QuorumPolicy`. -/
structure QuorumPolicy where
  requireConsistency : Bool
  requireDistinctRuns : Bool
  requireSameBaseHead : Bool
  requireSameManifest : Bool
  candidateTree : Option String
  baseHead : Option String
  obligations : List QuorumObligation
  deriving DecidableEq, Repr

/-- One witness entry inside a `QuorumBundle` carrying its receipt, leaf digest,
committed index, and RFC 9162 inclusion proof. -/
structure QuorumWitness (D : Type) where
  obligationId : String
  runId : String
  receipt : FullReceipt
  leaf : D
  idx : Nat
  incProof : List D
  deriving DecidableEq, Repr

/-- Checks that every string in `xs` is pairwise distinct. -/
def uniqueIds : List String → Bool
  | [] => true
  | x :: xs => !(xs.any (fun y => y == x)) && uniqueIds xs

/-- Checks that all strings in `xs` are equal to the first element (vacuously true if empty). -/
def allEqual : List String → Bool
  | [] => true
  | x :: xs => xs.all (fun y => y == x)

/-- Looks up the witness claimed for `obId`. -/
def findWitness {D : Type} (witnesses : List (QuorumWitness D)) (obId : String) :
    Option (QuorumWitness D) :=
  witnesses.find? (fun w => w.obligationId == obId)

/-- Matches every obligation in `obs` to its corresponding witness in `witnesses`. -/
def matchObligations {D : Type} (witnesses : List (QuorumWitness D)) :
    List QuorumObligation → Option (List (QuorumObligation × QuorumWitness D))
  | [] => some []
  | ob :: rest =>
      match findWitness witnesses ob.id, matchObligations witnesses rest with
      | some w, some tail => some ((ob, w) :: tail)
      | _, _ => none

/-- Verifies the bundle's shared RFC 9162 consistency proof against optional
pinned earlier checkpoint `(earlierSize, earlierRoot)`, returning `none` on
cryptographic failure or `some consistencyVerified` on success. -/
def checkQuorumConsistency {D : Type} [BEq D] (H : HashAlg D)
    (curSize : Nat) (curRoot : D) (earlierSize : Nat) (earlierRoot : D)
    (conProof : Option (List D)) (pinEarlier : Bool) : Option Bool :=
  if pinEarlier then
    match conProof with
    | some cp =>
        if verifyConsistencyBits H earlierSize curSize earlierRoot curRoot cp then
          some true
        else
          none
    | none =>
        if (earlierSize == curSize && earlierRoot == curRoot) ||
           (earlierSize == 0 && earlierRoot == H.empty) then
          some true
        else
          none
  else
    match conProof with
    | some cp =>
        if verifyConsistencyBits H earlierSize curSize earlierRoot curRoot cp then
          some true
        else
          none
    | none => some false

/-- Executable end-to-end offline multi-receipt quorum bundle verifier matching
`src/ledger/quorum.rs::evaluate_quorum_bundle_policy`. -/
def verifyQuorumBundle {D : Type} [BEq D] (H : HashAlg D)
    (policy : QuorumPolicy) (bundleCandidateTree : String)
    (curSize : Nat) (curRoot : D) (earlierSize : Nat) (earlierRoot : D)
    (conProof : Option (List D)) (pinEarlier : Bool)
    (witnesses : List (QuorumWitness D)) : Bool :=
  if policy.obligations.isEmpty || witnesses.isEmpty then
    false
  else if !uniqueIds (witnesses.map (·.obligationId)) then
    false
  else
    match checkQuorumConsistency H curSize curRoot earlierSize earlierRoot conProof pinEarlier with
    | none => false
    | some conVerified =>
        let cryptoOk := witnesses.all (fun w =>
          admitDisposition w.receipt.toSpec &&
          verifyInclusionBits H w.leaf w.idx curSize curRoot w.incProof &&
          (w.receipt.candidateTree == bundleCandidateTree))
        if !cryptoOk then
          false
        else
          match matchObligations witnesses policy.obligations with
          | none => false
          | some matched =>
              (!policy.requireConsistency || conVerified) &&
              optMatches policy.candidateTree bundleCandidateTree &&
              matched.all (fun (_, w) => optMatches policy.baseHead w.receipt.baseHead) &&
              (!policy.requireSameBaseHead ||
                allEqual (matched.map (fun (_, w) => w.receipt.baseHead))) &&
              (!policy.requireSameManifest ||
                allEqual (matched.map (fun (_, w) => w.receipt.manifestSha256))) &&
              (!policy.requireDistinctRuns ||
                uniqueIds (matched.map (fun (_, w) => w.runId))) &&
              matched.all (fun (ob, w) => evaluatePolicy ob.policy w.receipt false)

/-- Partial order expressing that `tight` imposes every constraint of `loose`
(and possibly stricter constraints or additional obligations). -/
structure QuorumPolicyTighter (loose tight : QuorumPolicy) : Prop where
  requireConsistency : loose.requireConsistency = true → tight.requireConsistency = true
  requireDistinctRuns : loose.requireDistinctRuns = true → tight.requireDistinctRuns = true
  requireSameBaseHead : loose.requireSameBaseHead = true → tight.requireSameBaseHead = true
  requireSameManifest : loose.requireSameManifest = true → tight.requireSameManifest = true
  candidateTree : OptionTighter loose.candidateTree tight.candidateTree
  baseHead : OptionTighter loose.baseHead tight.baseHead
  obligationsNonEmpty : loose.obligations ≠ []
  obligationsDistinct : (loose.obligations.map (·.id)).Nodup
  obligations :
    ∀ ob ∈ loose.obligations,
      ∃ obTight ∈ tight.obligations,
        obTight.id = ob.id ∧ PolicyTighter ob.policy obTight.policy

private theorem uniqueIds_iff_nodup (xs : List String) :
    uniqueIds xs = true ↔ xs.Nodup := by
  induction xs with
  | nil => simp [uniqueIds]
  | cons x rest ih =>
      simp only [uniqueIds, List.nodup_cons, Bool.and_eq_true, Bool.not_eq_true', ih]
      constructor
      · rintro ⟨hNone, hRest⟩
        refine ⟨?_, hRest⟩
        intro hMem
        have hAny : rest.any (fun y => y == x) = true :=
          List.any_eq_true.mpr ⟨x, hMem, by simp⟩
        rw [hNone] at hAny
        cases hAny
      · rintro ⟨hNotMem, hRest⟩
        refine ⟨?_, hRest⟩
        cases hAny : rest.any (fun y => y == x) with
        | false => rfl
        | true =>
            rcases List.any_eq_true.mp hAny with ⟨y, hyMem, hyEq⟩
            simp only [beq_iff_eq] at hyEq
            subst hyEq
            exact False.elim (hNotMem hyMem)

private theorem allEqual_iff (xs : List String) :
    allEqual xs = true ↔ ∀ x ∈ xs, ∀ y ∈ xs, x = y := by
  cases xs with
  | nil =>
      simp [allEqual]
  | cons a rest =>
      simp only [allEqual, List.all_eq_true, beq_iff_eq]
      constructor
      · intro hAll x hx y hy
        have hxEq : x = a := by
          rcases List.mem_cons.mp hx with rfl | hx'
          · rfl
          · exact hAll x hx'
        have hyEq : y = a := by
          rcases List.mem_cons.mp hy with rfl | hy'
          · rfl
          · exact hAll y hy'
        rw [hxEq, hyEq]
      · intro hPair y hy
        exact hPair y (List.mem_cons_of_mem a hy) a (List.mem_cons_self ..)

private theorem nodup_getElem_inj {α : Type} {xs : List α} (hNodup : xs.Nodup)
    {i j : Nat} (hi : i < xs.length) (hj : j < xs.length)
    (hEq : xs[i]'hi = xs[j]'hj) : i = j := by
  induction xs generalizing i j with
  | nil => cases hi
  | cons x rest ih =>
      rw [List.nodup_cons] at hNodup
      rcases hNodup with ⟨hNotMem, hRest⟩
      cases i with
      | zero =>
          cases j with
          | zero => rfl
          | succ j' =>
              simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hEq
              have hMem : x ∈ rest := by
                rw [hEq]
                exact List.getElem_mem (Nat.lt_of_succ_lt_succ hj)
              exact False.elim (hNotMem hMem)
      | succ i' =>
          cases j with
          | zero =>
              simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hEq
              have hMem : x ∈ rest := by
                rw [← hEq]
                exact List.getElem_mem (Nat.lt_of_succ_lt_succ hi)
              exact False.elim (hNotMem hMem)
          | succ j' =>
              simp only [List.getElem_cons_succ] at hEq
              exact congrArg Nat.succ (ih hRest (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) hEq)

private theorem nodup_of_map {α β : Type} (f : α → β) {xs : List α}
    (h : (xs.map f).Nodup) : xs.Nodup := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
      simp only [List.map_cons, List.nodup_cons] at h
      rw [List.nodup_cons]
      refine ⟨?_, ih h.2⟩
      intro hMem
      exact h.1 (List.mem_map.mpr ⟨x, hMem, rfl⟩)

private theorem findWitness_mem {D : Type} {ws : List (QuorumWitness D)} {obId : String}
    {w : QuorumWitness D} (h : findWitness ws obId = some w) :
    w ∈ ws ∧ w.obligationId = obId := by
  induction ws with
  | nil => simp [findWitness] at h
  | cons x rest ih =>
      unfold findWitness at h
      simp only [List.find?_cons] at h
      cases hEq : (x.obligationId == obId) with
      | true =>
          rw [hEq] at h
          injection h with hW
          subst hW
          exact ⟨List.mem_cons_self .., beq_iff_eq.mp hEq⟩
      | false =>
          rw [hEq] at h
          obtain ⟨hMem, hId⟩ := ih h
          exact ⟨List.mem_cons_of_mem x hMem, hId⟩

private theorem findWitness_of_mem_nodup {D : Type} {ws : List (QuorumWitness D)}
    (hNodup : (ws.map (·.obligationId)).Nodup) {w : QuorumWitness D} (hw : w ∈ ws) :
    findWitness ws w.obligationId = some w := by
  induction ws with
  | nil => cases hw
  | cons x rest ih =>
      simp only [List.map_cons, List.nodup_cons] at hNodup
      rcases hNodup with ⟨hNotMem, hRestNodup⟩
      unfold findWitness
      simp only [List.find?_cons]
      rcases List.mem_cons.mp hw with rfl | hwRest
      · simp
      · have hNe : (x.obligationId == w.obligationId) = false := by
          cases hEq : (x.obligationId == w.obligationId) with
          | false => rfl
          | true =>
              have hIdEq : x.obligationId = w.obligationId := beq_iff_eq.mp hEq
              have hIn : x.obligationId ∈ rest.map (·.obligationId) :=
                List.mem_map.mpr ⟨w, hwRest, hIdEq.symm⟩
              exact False.elim (hNotMem hIn)
        rw [hNe]
        exact ih hRestNodup hwRest

private theorem matchObligations_mem {D : Type} {ws : List (QuorumWitness D)}
    {obs : List QuorumObligation} {matched : List (QuorumObligation × QuorumWitness D)}
    (hM : matchObligations ws obs = some matched) :
    (∀ ob ∈ obs, ∃ w, findWitness ws ob.id = some w ∧ (ob, w) ∈ matched) ∧
    (∀ p ∈ matched, p.1 ∈ obs ∧ findWitness ws p.1.id = some p.2 ∧ p.2 ∈ ws ∧ p.2.obligationId = p.1.id) := by
  induction obs generalizing matched with
  | nil =>
      simp [matchObligations] at hM
      subst hM
      simp
  | cons ob rest ih =>
      unfold matchObligations at hM
      cases hFind : findWitness ws ob.id with
      | none => rw [hFind] at hM; cases hM
      | some w =>
          cases hTail : matchObligations ws rest with
          | none => rw [hFind, hTail] at hM; cases hM
          | some tail =>
              rw [hFind, hTail] at hM
              injection hM with hEq
              subst hEq
              obtain ⟨ihFwd, ihBwd⟩ := ih hTail
              constructor
              · intro ob' hMem
                rcases List.mem_cons.mp hMem with rfl | hRest
                · exact ⟨w, hFind, List.mem_cons_self ..⟩
                · obtain ⟨w', hF', hIn'⟩ := ihFwd ob' hRest
                  exact ⟨w', hF', List.mem_cons_of_mem _ hIn'⟩
              · intro p hMem
                rcases List.mem_cons.mp hMem with rfl | hRest
                · obtain ⟨hwMem, hwId⟩ := findWitness_mem hFind
                  exact ⟨List.mem_cons_self .., hFind, hwMem, hwId⟩
                · obtain ⟨hOb, hF, hwMem, hwId⟩ := ihBwd p hRest
                  exact ⟨List.mem_cons_of_mem _ hOb, hF, hwMem, hwId⟩

private theorem matchObligations_map_fst {D : Type} {ws : List (QuorumWitness D)}
    {obs : List QuorumObligation} {matched : List (QuorumObligation × QuorumWitness D)}
    (hM : matchObligations ws obs = some matched) :
    matched.map Prod.fst = obs := by
  induction obs generalizing matched with
  | nil =>
      simp [matchObligations] at hM
      subst hM
      rfl
  | cons ob rest ih =>
      unfold matchObligations at hM
      cases hFind : findWitness ws ob.id with
      | none => rw [hFind] at hM; cases hM
      | some w =>
          cases hTail : matchObligations ws rest with
          | none => rw [hFind, hTail] at hM; cases hM
          | some tail =>
              rw [hFind, hTail] at hM
              injection hM with hEq
              subst hEq
              simp [ih hTail]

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

private theorem checkQuorumConsistency_pinned_extends {Id D : Type} [BEq D] [LawfulBEq D]
    (H : HashAlg D)
    (leafHash : Entry Id FullReceipt → D)
    (hCF : CollisionFree H (fun d => ∃ e, leafHash e = d))
    (hLeafInj : ∀ {e1 e2}, leafHash e1 = leafHash e2 → e1 = e2)
    (earlierLog curLog : Log Id FullReceipt)
    (conProof : Option (List D)) {conVerified : Bool}
    (hCon : checkQuorumConsistency H curLog.length (merkleHash H (curLog.map leafHash))
      earlierLog.length (merkleHash H (earlierLog.map leafHash)) conProof true = some conVerified) :
    conVerified = true ∧ Extends earlierLog curLog := by
  unfold checkQuorumConsistency at hCon
  simp only [↓reduceIte] at hCon
  cases conProof with
  | some cp =>
      dsimp only at hCon
      cases hBits : verifyConsistencyBits H earlierLog.length curLog.length
          (merkleHash H (earlierLog.map leafHash)) (merkleHash H (curLog.map leafHash)) cp with
      | false =>
          rw [hBits] at hCon
          simp at hCon
      | true =>
          rw [hBits] at hCon
          simp only [↓reduceIte, Option.some.injEq] at hCon
          refine ⟨hCon.symm, ?_⟩
          exact verifyConsistencyBits_sound_extends H leafHash hCF hLeafInj earlierLog curLog cp hBits
  | none =>
      dsimp only at hCon
      cases hTriv : ((earlierLog.length == curLog.length &&
            merkleHash H (earlierLog.map leafHash) == merkleHash H (curLog.map leafHash)) ||
           (earlierLog.length == 0 && merkleHash H (earlierLog.map leafHash) == H.empty)) with
      | false =>
          rw [hTriv] at hCon
          simp at hCon
      | true =>
          rw [hTriv] at hCon
          simp only [↓reduceIte, Option.some.injEq] at hCon
          refine ⟨hCon.symm, ?_⟩
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hTriv
          rcases hTriv with ⟨_, hRootEq⟩ | ⟨hZero, _⟩
          · have hMapEq : earlierLog.map leafHash = curLog.map leafHash :=
              merkleHash_injective H (fun d => ∃ e, leafHash e = d) hCF
                (earlierLog.map leafHash) (curLog.map leafHash)
                (by
                  intro d hd
                  rcases List.mem_map.mp hd with ⟨e, _, rfl⟩
                  exact ⟨e, rfl⟩)
                (by
                  intro d hd
                  rcases List.mem_map.mp hd with ⟨e, _, rfl⟩
                  exact ⟨e, rfl⟩)
                hRootEq
            have hLogEq : earlierLog = curLog := list_map_inj hLeafInj hMapEq
            exact ⟨[], by simp [hLogEq]⟩
          · have hNil : earlierLog = [] := List.eq_nil_of_length_eq_zero hZero
            exact ⟨curLog, by simp [hNil]⟩

/-- Helper unpacking `verifyQuorumBundle = true` into its structural,
cryptographic, and matched-obligation guarantees. -/
private theorem verifyQuorumBundle_elim {D : Type} [BEq D]
    {H : HashAlg D} {policy : QuorumPolicy} {bundleCandidateTree : String}
    {curSize : Nat} {curRoot : D} {earlierSize : Nat} {earlierRoot : D}
    {conProof : Option (List D)} {pinEarlier : Bool}
    {witnesses : List (QuorumWitness D)}
    (hVer : verifyQuorumBundle H policy bundleCandidateTree curSize curRoot
      earlierSize earlierRoot conProof pinEarlier witnesses = true) :
    ∃ conVerified matched,
      policy.obligations ≠ [] ∧
      witnesses ≠ [] ∧
      uniqueIds (witnesses.map (·.obligationId)) = true ∧
      checkQuorumConsistency H curSize curRoot earlierSize earlierRoot conProof pinEarlier =
        some conVerified ∧
      (∀ w ∈ witnesses,
        admitDisposition w.receipt.toSpec = true ∧
        verifyInclusionBits H w.leaf w.idx curSize curRoot w.incProof = true ∧
        w.receipt.candidateTree = bundleCandidateTree) ∧
      matchObligations witnesses policy.obligations = some matched ∧
      (!policy.requireConsistency || conVerified) = true ∧
      optMatches policy.candidateTree bundleCandidateTree = true ∧
      (∀ p ∈ matched, optMatches policy.baseHead p.2.receipt.baseHead = true) ∧
      (!policy.requireSameBaseHead ||
        allEqual (matched.map (fun (_, w) => w.receipt.baseHead))) = true ∧
      (!policy.requireSameManifest ||
        allEqual (matched.map (fun (_, w) => w.receipt.manifestSha256))) = true ∧
      (!policy.requireDistinctRuns ||
        uniqueIds (matched.map (fun (_, w) => w.runId))) = true ∧
      (∀ p ∈ matched, evaluatePolicy p.1.policy p.2.receipt false = true) := by
  unfold verifyQuorumBundle at hVer
  cases hEmpty : (policy.obligations.isEmpty || witnesses.isEmpty) with
  | true => rw [hEmpty] at hVer; simp at hVer
  | false =>
      rw [hEmpty] at hVer
      simp only [Bool.false_eq_true, ↓reduceIte] at hVer
      have hNotEmpty : policy.obligations ≠ [] ∧ witnesses ≠ [] := by
        simpa [Bool.or_eq_false_iff, List.isEmpty_eq_false_iff] using hEmpty
      cases hUniq : uniqueIds (witnesses.map (·.obligationId)) with
      | false => rw [hUniq] at hVer; simp at hVer
      | true =>
          rw [hUniq] at hVer
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hVer
          cases hCon : checkQuorumConsistency H curSize curRoot earlierSize earlierRoot conProof pinEarlier with
          | none => rw [hCon] at hVer; simp at hVer
          | some conVerified =>
              rw [hCon] at hVer
              dsimp only at hVer
              cases hCrypto : witnesses.all (fun w =>
                  admitDisposition w.receipt.toSpec &&
                  verifyInclusionBits H w.leaf w.idx curSize curRoot w.incProof &&
                  (w.receipt.candidateTree == bundleCandidateTree)) with
              | false => rw [hCrypto] at hVer; simp at hVer
              | true =>
                  rw [hCrypto] at hVer
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hVer
                  cases hMatch : matchObligations witnesses policy.obligations with
                  | none => rw [hMatch] at hVer; simp at hVer
                  | some matched =>
                      rw [hMatch] at hVer
                      simp only [Bool.and_eq_true] at hVer
                      rcases hVer with ⟨⟨⟨⟨⟨⟨hReqCon, hTree⟩, hBase⟩, hSameBase⟩, hSameMan⟩, hDist⟩, hEval⟩
                      refine ⟨conVerified, matched, hNotEmpty.1, hNotEmpty.2, rfl, rfl, ?_, rfl,
                        hReqCon, hTree, ?_, hSameBase, hSameMan, hDist, ?_⟩
                      · intro w hw
                        have hW := (List.all_eq_true.mp hCrypto) w hw
                        simp only [Bool.and_eq_true, beq_iff_eq] at hW
                        exact ⟨hW.1.1, hW.1.2, hW.2⟩
                      · intro p hp
                        exact (List.all_eq_true.mp hBase) p hp
                      · intro p hp
                        exact (List.all_eq_true.mp hEval) p hp

/-- End-to-end multi-receipt quorum soundness under a pinned earlier checkpoint:
acceptance proves append-only extension `Extends earlierLog curLog`, and every
obligation in `policy.obligations` is witnessed by an admitted, committed entry
at `curLog[w.idx]` with retroactive immutability, uniform `candidateTree`,
optional `candidateTree`/`baseHead` pins, and full `evaluatePolicy` satisfaction. -/
theorem verifyQuorumBundle_sound_all_obligations {D : Type} [BEq D] [LawfulBEq D]
    (H : HashAlg D)
    (leafHash : Entry String FullReceipt → D)
    (hCF : CollisionFree H (fun d => ∃ e, leafHash e = d))
    (hLeafInj : ∀ {e1 e2}, leafHash e1 = leafHash e2 → e1 = e2)
    (policy : QuorumPolicy) (bundleCandidateTree : String)
    (earlierLog curLog : Log String FullReceipt)
    (conProof : Option (List D))
    (witnesses : List (QuorumWitness D))
    (hLeafBound : ∀ w ∈ witnesses, w.leaf = leafHash ⟨w.runId, w.receipt⟩)
    (hVer : verifyQuorumBundle H policy bundleCandidateTree
      curLog.length (merkleHash H (curLog.map leafHash))
      earlierLog.length (merkleHash H (earlierLog.map leafHash))
      conProof true witnesses = true) :
    Extends earlierLog curLog ∧
    optMatches policy.candidateTree bundleCandidateTree = true ∧
    ∀ ob ∈ policy.obligations,
      ∃ w ∈ witnesses,
        ∃ hIdx : w.idx < curLog.length,
          w.obligationId = ob.id ∧
          admitDisposition w.receipt.toSpec = true ∧
          (⟨w.runId, w.receipt⟩ : Entry String FullReceipt) = curLog[w.idx]'hIdx ∧
          (∀ hEarly : w.idx < earlierLog.length, earlierLog[w.idx]'hEarly = ⟨w.runId, w.receipt⟩) ∧
          w.receipt.candidateTree = bundleCandidateTree ∧
          optMatches policy.baseHead w.receipt.baseHead = true ∧
          evaluatePolicy ob.policy w.receipt false = true := by
  obtain ⟨_, matched, _, _, _, hCon, hCrypto, hMatch, _, hTree, hBase, _, _, _, hEval⟩ :=
    verifyQuorumBundle_elim hVer
  obtain ⟨_, hExt⟩ := checkQuorumConsistency_pinned_extends H leafHash hCF hLeafInj earlierLog curLog conProof hCon
  refine ⟨hExt, hTree, ?_⟩
  obtain ⟨hFwd, hBwd⟩ := matchObligations_mem hMatch
  intro ob hObMem
  obtain ⟨w, _, hPairMem⟩ := hFwd ob hObMem
  obtain ⟨_, _, hwMem, hwId⟩ := hBwd (ob, w) hPairMem
  obtain ⟨hAdmit, hInc, hCandEq⟩ := hCrypto w hwMem
  have hLeafW : w.leaf = leafHash ⟨w.runId, w.receipt⟩ := hLeafBound w hwMem
  have hIdx : w.idx < curLog.length := by
    unfold verifyInclusionBits at hInc
    by_cases hBad : curLog.length = 0 ∨ curLog.length ≤ w.idx
    · rcases hBad with h0 | hGe
      · simp [h0] at hInc
      · have hCond : (curLog.length == 0 || decide (w.idx ≥ curLog.length)) = true := by
          have : decide (w.idx ≥ curLog.length) = true := by simp [hGe]
          simp [this]
        rw [hCond] at hInc
        simp at hInc
    · omega
  have hIdxMap : w.idx < (curLog.map leafHash).length := by simpa using hIdx
  have hLeafEq : w.leaf = (curLog.map leafHash)[w.idx]'hIdxMap :=
    verifyInclusionBits_sound H (fun d => ∃ e, leafHash e = d) hCF
      (curLog.map leafHash) w.leaf w.idx w.incProof hIdxMap (by simpa [List.length_map] using hInc)
  rw [hLeafW, List.getElem_map] at hLeafEq
  have hEntryEq : (⟨w.runId, w.receipt⟩ : Entry String FullReceipt) = curLog[w.idx]'hIdx :=
    hLeafInj hLeafEq
  have hRetro : ∀ hEarly : w.idx < earlierLog.length, earlierLog[w.idx]'hEarly = ⟨w.runId, w.receipt⟩ := by
    intro hEarly
    rcases hExt with ⟨suffix, hApp⟩
    have hGet : earlierLog[w.idx]'hEarly = curLog[w.idx]'hIdx := by
      simp [hApp, List.getElem_append_left hEarly]
    rw [hGet, ← hEntryEq]
  exact ⟨w, hwMem, hIdx, hwId, hAdmit, hEntryEq, hRetro, hCandEq, hBase (ob, w) hPairMem, hEval (ob, w) hPairMem⟩

/-- Distinct-run soundness: when `requireDistinctRuns = true`, the matched
obligation witnesses have pairwise distinct `runId`s. -/
theorem verifyQuorumBundle_sound_distinct_runs {D : Type} [BEq D]
    (H : HashAlg D) (policy : QuorumPolicy) (bundleCandidateTree : String)
    (curSize : Nat) (curRoot : D) (earlierSize : Nat) (earlierRoot : D)
    (conProof : Option (List D)) (pinEarlier : Bool)
    (witnesses : List (QuorumWitness D))
    (hReqDistinct : policy.requireDistinctRuns = true)
    (hVer : verifyQuorumBundle H policy bundleCandidateTree curSize curRoot
      earlierSize earlierRoot conProof pinEarlier witnesses = true) :
    ∃ matched,
      matchObligations witnesses policy.obligations = some matched ∧
      (matched.map (fun (_, w) => w.runId)).Nodup := by
  obtain ⟨_, matched, _, _, _, _, _, hMatch, _, _, _, _, _, hDist, _⟩ :=
    verifyQuorumBundle_elim hVer
  rw [hReqDistinct] at hDist
  simp only [Bool.not_true, Bool.false_or] at hDist
  exact ⟨matched, hMatch, (uniqueIds_iff_nodup _).mp hDist⟩

/-- Uniform subject soundness: all matched witnesses agree on `candidateTree`,
plus uniform `baseHead` when `requireSameBaseHead = true` and uniform
`manifestSha256` when `requireSameManifest = true`. -/
theorem verifyQuorumBundle_sound_uniform_subject {D : Type} [BEq D]
    (H : HashAlg D) (policy : QuorumPolicy) (bundleCandidateTree : String)
    (curSize : Nat) (curRoot : D) (earlierSize : Nat) (earlierRoot : D)
    (conProof : Option (List D)) (pinEarlier : Bool)
    (witnesses : List (QuorumWitness D))
    (hVer : verifyQuorumBundle H policy bundleCandidateTree curSize curRoot
      earlierSize earlierRoot conProof pinEarlier witnesses = true) :
    ∃ matched,
      matchObligations witnesses policy.obligations = some matched ∧
      ∀ p1 ∈ matched, ∀ p2 ∈ matched,
        p1.2.receipt.candidateTree = p2.2.receipt.candidateTree ∧
        (policy.requireSameBaseHead = true → p1.2.receipt.baseHead = p2.2.receipt.baseHead) ∧
        (policy.requireSameManifest = true →
          p1.2.receipt.manifestSha256 = p2.2.receipt.manifestSha256) := by
  obtain ⟨_, matched, _, _, _, _, hCrypto, hMatch, _, _, _, hSameBase, hSameMan, _, _⟩ :=
    verifyQuorumBundle_elim hVer
  obtain ⟨_, hBwd⟩ := matchObligations_mem hMatch
  refine ⟨matched, hMatch, ?_⟩
  intro p1 hp1 p2 hp2
  have hw1 := (hBwd p1 hp1).2.2.1
  have hw2 := (hBwd p2 hp2).2.2.1
  have hc1 := (hCrypto p1.2 hw1).2.2
  have hc2 := (hCrypto p2.2 hw2).2.2
  refine ⟨hc1.trans hc2.symm, ?_, ?_⟩
  · intro hReq
    rw [hReq] at hSameBase
    simp only [Bool.not_true, Bool.false_or] at hSameBase
    have hAll := (allEqual_iff _).mp hSameBase
    exact hAll p1.2.receipt.baseHead (List.mem_map.mpr ⟨p1, hp1, rfl⟩)
      p2.2.receipt.baseHead (List.mem_map.mpr ⟨p2, hp2, rfl⟩)
  · intro hReq
    rw [hReq] at hSameMan
    simp only [Bool.not_true, Bool.false_or] at hSameMan
    have hAll := (allEqual_iff _).mp hSameMan
    exact hAll p1.2.receipt.manifestSha256 (List.mem_map.mpr ⟨p1, hp1, rfl⟩)
      p2.2.receipt.manifestSha256 (List.mem_map.mpr ⟨p2, hp2, rfl⟩)

/-- Anti-replay theorem: if `requireDistinctRuns = true` and two distinct
obligation positions `i ≠ j` resolve to witnesses with the same `runId`,
`verifyQuorumBundle` rejects the bundle. -/
theorem verifyQuorumBundle_rejects_duplicate_run {D : Type} [BEq D]
    (H : HashAlg D) (policy : QuorumPolicy) (bundleCandidateTree : String)
    (curSize : Nat) (curRoot : D) (earlierSize : Nat) (earlierRoot : D)
    (conProof : Option (List D)) (pinEarlier : Bool)
    (witnesses : List (QuorumWitness D))
    (hReqDistinct : policy.requireDistinctRuns = true)
    (i j : Nat) (hi : i < policy.obligations.length) (hj : j < policy.obligations.length)
    (hNe : i ≠ j) (w1 w2 : QuorumWitness D)
    (hf1 : findWitness witnesses (policy.obligations[i]'hi).id = some w1)
    (hf2 : findWitness witnesses (policy.obligations[j]'hj).id = some w2)
    (hSameRun : w1.runId = w2.runId) :
    verifyQuorumBundle H policy bundleCandidateTree curSize curRoot
      earlierSize earlierRoot conProof pinEarlier witnesses = false := by
  cases hVer : verifyQuorumBundle H policy bundleCandidateTree curSize curRoot
      earlierSize earlierRoot conProof pinEarlier witnesses with
  | false => rfl
  | true =>
      obtain ⟨matched, hMatch, hNodup⟩ :=
        verifyQuorumBundle_sound_distinct_runs H policy bundleCandidateTree curSize curRoot
          earlierSize earlierRoot conProof pinEarlier witnesses hReqDistinct hVer
      have hFst : matched.map Prod.fst = policy.obligations := matchObligations_map_fst hMatch
      have hLenEq : matched.length = policy.obligations.length := by
        have := congrArg List.length hFst
        simpa [List.length_map] using this
      have hiM : i < matched.length := hLenEq.symm ▸ hi
      have hjM : j < matched.length := hLenEq.symm ▸ hj
      obtain ⟨_, hBwd⟩ := matchObligations_mem hMatch
      have hObI : (matched[i]'hiM).1 = policy.obligations[i]'hi := by
        have := congrArg (fun l => l[i]?) hFst
        simp only [List.getElem?_map, List.getElem?_eq_getElem hiM, List.getElem?_eq_getElem hi,
          Option.map_some, Option.some.injEq] at this
        exact this
      have hObJ : (matched[j]'hjM).1 = policy.obligations[j]'hj := by
        have := congrArg (fun l => l[j]?) hFst
        simp only [List.getElem?_map, List.getElem?_eq_getElem hjM, List.getElem?_eq_getElem hj,
          Option.map_some, Option.some.injEq] at this
        exact this
      have hW1Eq : (matched[i]'hiM).2 = w1 := by
        have hF := (hBwd (matched[i]'hiM) (List.getElem_mem hiM)).2.1
        rw [hObI, hf1] at hF
        exact (Option.some.inj hF).symm
      have hW2Eq : (matched[j]'hjM).2 = w2 := by
        have hF := (hBwd (matched[j]'hjM) (List.getElem_mem hjM)).2.1
        rw [hObJ, hf2] at hF
        exact (Option.some.inj hF).symm
      have hRunsEq : (matched.map (fun (_, w) => w.runId))[i]'(by simpa using hiM) =
          (matched.map (fun (_, w) => w.runId))[j]'(by simpa using hjM) := by
        simp only [List.getElem_map, hW1Eq, hW2Eq, hSameRun]
      have hIdxEq : i = j :=
        nodup_getElem_inj hNodup (by simpa using hiM) (by simpa using hjM) hRunsEq
      exact False.elim (hNe hIdxEq)

private theorem nodup_of_sublist_map_inj {α β : Type} {f : α → β} {xs ys : List α}
    (hNodupYs : (ys.map f).Nodup)
    (hNodupXs : xs.Nodup)
    (hSub : ∀ x ∈ xs, x ∈ ys) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
      rw [List.nodup_cons] at hNodupXs
      rcases hNodupXs with ⟨hNotInRest, hRestNodup⟩
      simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hRestNodup (fun z hz => hSub z (List.mem_cons_of_mem x hz))⟩
      intro hMem
      rcases List.mem_map.mp hMem with ⟨z, hzRest, hfz⟩
      have hxInYs : x ∈ ys := hSub x (List.mem_cons_self ..)
      have hzInYs : z ∈ ys := hSub z (List.mem_cons_of_mem x hzRest)
      rcases List.getElem_of_mem hxInYs with ⟨ix, hix, hxEq⟩
      rcases List.getElem_of_mem hzInYs with ⟨iz, hiz, hzEq⟩
      have hMapEq : (ys.map f)[iz]'(by simpa using hiz) = (ys.map f)[ix]'(by simpa using hix) := by
        simp [hxEq, hzEq, hfz]
      have hIdxEq : iz = ix :=
        nodup_getElem_inj hNodupYs (by simpa using hiz) (by simpa using hix) hMapEq
      subst hIdxEq
      have hzEqX : z = x := hzEq.symm.trans hxEq
      subst hzEqX
      exact hNotInRest hzRest

private theorem optMatches_tight {loose tight : Option String} {actual : String}
    (hT : OptionTighter loose tight) (hOk : optMatches tight actual = true) :
    optMatches loose actual = true := by
  cases loose with
  | none => rfl
  | some exp =>
      rw [hT exp rfl] at hOk
      exact hOk

/-- Monotonicity of quorum policies: tightening any combination of global
flags, Git OID pins, or obligation requirements (or adding new obligations)
never admits a bundle rejected by the looser quorum policy. -/
theorem verifyQuorumBundle_monotone_tighten {D : Type} [BEq D]
    (H : HashAlg D) (loose tight : QuorumPolicy) (bundleCandidateTree : String)
    (curSize : Nat) (curRoot : D) (earlierSize : Nat) (earlierRoot : D)
    (conProof : Option (List D)) (pinEarlier : Bool)
    (witnesses : List (QuorumWitness D))
    (hTighter : QuorumPolicyTighter loose tight)
    (hVer : verifyQuorumBundle H tight bundleCandidateTree curSize curRoot
      earlierSize earlierRoot conProof pinEarlier witnesses = true) :
    verifyQuorumBundle H loose bundleCandidateTree curSize curRoot
      earlierSize earlierRoot conProof pinEarlier witnesses = true := by
  obtain ⟨conVerified, matchedTight, _, hWitNe, hUniqWit, hCon, hCrypto, hMatchTight,
    hReqCon, hTree, hBase, hSameBase, hSameMan, hDist, hEval⟩ :=
    verifyQuorumBundle_elim hVer
  obtain ⟨hTightFwd, _⟩ := matchObligations_mem hMatchTight
  have hLooseMatch : ∃ matchedLoose, matchObligations witnesses loose.obligations = some matchedLoose := by
    suffices ∀ obs : List QuorumObligation,
        (∀ ob ∈ obs, ∃ obTight ∈ tight.obligations, obTight.id = ob.id) →
        ∃ m, matchObligations witnesses obs = some m by
      exact this loose.obligations (fun ob hOb => by
        obtain ⟨obT, hInT, hId, _⟩ := hTighter.obligations ob hOb
        exact ⟨obT, hInT, hId⟩)
    intro obs hSub
    induction obs with
    | nil => exact ⟨[], rfl⟩
    | cons ob rest ih =>
        obtain ⟨obT, hInT, hId⟩ := hSub ob (List.mem_cons_self ..)
        obtain ⟨w, hFind, _⟩ := hTightFwd obT hInT
        rw [hId] at hFind
        obtain ⟨tail, hTail⟩ := ih (fun o ho => hSub o (List.mem_cons_of_mem _ ho))
        exact ⟨(ob, w) :: tail, by simp [matchObligations, hFind, hTail]⟩
  rcases hLooseMatch with ⟨matchedLoose, hMatchLoose⟩
  obtain ⟨_, hLooseBwd⟩ := matchObligations_mem hMatchLoose
  have hWitnessSub : ∀ p ∈ matchedLoose, ∃ q ∈ matchedTight, q.2 = p.2 ∧ PolicyTighter p.1.policy q.1.policy := by
    intro p hp
    obtain ⟨hObLoose, hFindP, _, _⟩ := hLooseBwd p hp
    obtain ⟨obT, hInT, hIdEq, hPolT⟩ := hTighter.obligations p.1 hObLoose
    obtain ⟨wT, hFindT, hPairT⟩ := hTightFwd obT hInT
    rw [hIdEq, hFindP] at hFindT
    injection hFindT with hWEq
    exact ⟨(obT, wT), hPairT, hWEq.symm, hPolT⟩
  unfold verifyQuorumBundle
  have hLooseEmpty : loose.obligations.isEmpty = false := by
    cases h : loose.obligations with
    | nil => exact False.elim (hTighter.obligationsNonEmpty h)
    | cons _ _ => rfl
  have hWitEmpty : witnesses.isEmpty = false := by
    cases h : witnesses with
    | nil => exact False.elim (hWitNe h)
    | cons _ _ => rfl
  have hCryptoAll : witnesses.all (fun w =>
      admitDisposition w.receipt.toSpec &&
      verifyInclusionBits H w.leaf w.idx curSize curRoot w.incProof &&
      (w.receipt.candidateTree == bundleCandidateTree)) = true := by
    refine List.all_eq_true.mpr ?_
    intro w hw
    obtain ⟨hA, hI, hC⟩ := hCrypto w hw
    simp [hA, hI, hC]
  simp only [hLooseEmpty, hWitEmpty, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    hUniqWit, Bool.not_true, hCon, hCryptoAll, hMatchLoose, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · cases hL : loose.requireConsistency with
    | false => simp
    | true =>
        rw [hTighter.requireConsistency hL] at hReqCon
        exact hReqCon
  · exact optMatches_tight hTighter.candidateTree hTree
  · refine List.all_eq_true.mpr ?_
    intro p hp
    obtain ⟨q, hqMem, hqW, _⟩ := hWitnessSub p hp
    rw [← hqW]
    exact optMatches_tight hTighter.baseHead (hBase q hqMem)
  · cases hL : loose.requireSameBaseHead with
    | false => simp
    | true =>
        rw [hTighter.requireSameBaseHead hL] at hSameBase
        simp only [Bool.not_true, Bool.false_or] at hSameBase ⊢
        have hTightAll := (allEqual_iff _).mp hSameBase
        refine (allEqual_iff _).mpr ?_
        intro x hx y hy
        rcases List.mem_map.mp hx with ⟨p1, hp1, rfl⟩
        rcases List.mem_map.mp hy with ⟨p2, hp2, rfl⟩
        obtain ⟨q1, hq1, hq1W, _⟩ := hWitnessSub p1 hp1
        obtain ⟨q2, hq2, hq2W, _⟩ := hWitnessSub p2 hp2
        rw [← hq1W, ← hq2W]
        exact hTightAll q1.2.receipt.baseHead (List.mem_map.mpr ⟨q1, hq1, rfl⟩)
          q2.2.receipt.baseHead (List.mem_map.mpr ⟨q2, hq2, rfl⟩)
  · cases hL : loose.requireSameManifest with
    | false => simp
    | true =>
        rw [hTighter.requireSameManifest hL] at hSameMan
        simp only [Bool.not_true, Bool.false_or] at hSameMan ⊢
        have hTightAll := (allEqual_iff _).mp hSameMan
        refine (allEqual_iff _).mpr ?_
        intro x hx y hy
        rcases List.mem_map.mp hx with ⟨p1, hp1, rfl⟩
        rcases List.mem_map.mp hy with ⟨p2, hp2, rfl⟩
        obtain ⟨q1, hq1, hq1W, _⟩ := hWitnessSub p1 hp1
        obtain ⟨q2, hq2, hq2W, _⟩ := hWitnessSub p2 hp2
        rw [← hq1W, ← hq2W]
        exact hTightAll q1.2.receipt.manifestSha256 (List.mem_map.mpr ⟨q1, hq1, rfl⟩)
          q2.2.receipt.manifestSha256 (List.mem_map.mpr ⟨q2, hq2, rfl⟩)
  · cases hL : loose.requireDistinctRuns with
    | false => simp
    | true =>
        rw [hTighter.requireDistinctRuns hL] at hDist
        simp only [Bool.not_true, Bool.false_or] at hDist ⊢
        have hTightNodup : (matchedTight.map (fun (_, w) => w.runId)).Nodup :=
          (uniqueIds_iff_nodup _).mp hDist
        have hLooseIdsNodup : (matchedLoose.map (fun p => p.1.id)).Nodup := by
          have hMap : matchedLoose.map (fun p => p.1.id) = loose.obligations.map (·.id) := by
            rw [← matchObligations_map_fst hMatchLoose, List.map_map]
            rfl
          rw [hMap]
          exact hTighter.obligationsDistinct
        have hLooseWitsNodup : (matchedLoose.map Prod.snd).Nodup := by
          have hMapId : (matchedLoose.map Prod.snd).map (·.obligationId) =
              matchedLoose.map (fun p => p.1.id) := by
            rw [List.map_map]
            refine List.map_congr_left ?_
            intro p hp
            exact (hLooseBwd p hp).2.2.2
          have hMappedNodup : ((matchedLoose.map Prod.snd).map (·.obligationId)).Nodup := by
            rw [hMapId]
            exact hLooseIdsNodup
          exact nodup_of_map (·.obligationId) hMappedNodup
        have hTightWitsRunNodup : ((matchedTight.map Prod.snd).map (·.runId)).Nodup := by
          rw [List.map_map]
          exact hTightNodup
        have hLooseRunsNodup : ((matchedLoose.map Prod.snd).map (·.runId)).Nodup :=
          nodup_of_sublist_map_inj hTightWitsRunNodup hLooseWitsNodup (fun w hw => by
            rcases List.mem_map.mp hw with ⟨p, hp, rfl⟩
            obtain ⟨q, hq, hqW, _⟩ := hWitnessSub p hp
            exact List.mem_map.mpr ⟨q, hq, hqW⟩)
        rw [List.map_map] at hLooseRunsNodup
        exact (uniqueIds_iff_nodup _).mpr hLooseRunsNodup
  · refine List.all_eq_true.mpr ?_
    intro p hp
    obtain ⟨q, hqMem, hqW, hPolT⟩ := hWitnessSub p hp
    rw [← hqW]
    exact evaluatePolicy_monotone p.1.policy q.1.policy q.2.receipt false hPolT (hEval q hqMem)

/-- Completeness of multi-receipt quorum verification: any valid committed
witness assignment in `curLog` extending `earlierLog` produces a `QuorumBundle`
(using `inclusionPath` and `subproof`) accepted by `verifyQuorumBundle`. -/
theorem verifyQuorumBundle_complete {D : Type} [BEq D] [LawfulBEq D]
    (H : HashAlg D)
    (leafHash : Entry String FullReceipt → D)
    (policy : QuorumPolicy) (bundleCandidateTree : String)
    (earlierLog curLog : Log String FullReceipt)
    (assign : QuorumObligation → Nat)
    (hObsNe : policy.obligations ≠ [])
    (hObsNodup : (policy.obligations.map (·.id)).Nodup)
    (hExt : Extends earlierLog curLog)
    (hCandPin : optMatches policy.candidateTree bundleCandidateTree = true)
    (hBound : ∀ ob ∈ policy.obligations, assign ob < curLog.length)
    (hEntryOk : ∀ ob (hMem : ob ∈ policy.obligations),
      let e := curLog[assign ob]'(hBound ob hMem)
      admitDisposition e.payload.toSpec = true ∧
      e.payload.candidateTree = bundleCandidateTree ∧
      optMatches policy.baseHead e.payload.baseHead = true ∧
      evaluatePolicy ob.policy e.payload false = true)
    (hSameBase : policy.requireSameBaseHead = true →
      ∀ ob1 (h1 : ob1 ∈ policy.obligations), ∀ ob2 (h2 : ob2 ∈ policy.obligations),
        (curLog[assign ob1]'(hBound ob1 h1)).payload.baseHead =
        (curLog[assign ob2]'(hBound ob2 h2)).payload.baseHead)
    (hSameMan : policy.requireSameManifest = true →
      ∀ ob1 (h1 : ob1 ∈ policy.obligations), ∀ ob2 (h2 : ob2 ∈ policy.obligations),
        (curLog[assign ob1]'(hBound ob1 h1)).payload.manifestSha256 =
        (curLog[assign ob2]'(hBound ob2 h2)).payload.manifestSha256)
    (hDistinct : policy.requireDistinctRuns = true →
      (policy.obligations.attach.map (fun ⟨ob, hMem⟩ =>
        (curLog[assign ob]'(hBound ob hMem)).runId)).Nodup) :
    let leaves := curLog.map leafHash
    let witnesses := policy.obligations.attach.map (fun ⟨ob, hMem⟩ =>
      let idx := assign ob
      let e := curLog[idx]'(hBound ob hMem)
      ({ obligationId := ob.id
         runId := e.runId
         receipt := e.payload
         leaf := leafHash e
         idx := idx
         incProof := inclusionPath H leaves idx } : QuorumWitness D))
    let conProof : Option (List D) :=
      if earlierLog.length = 0 ∨ earlierLog.length = curLog.length then
        none
      else
        some (subproof H leaves earlierLog.length true)
    verifyQuorumBundle H policy bundleCandidateTree
      curLog.length (merkleHash H leaves)
      earlierLog.length (merkleHash H (earlierLog.map leafHash))
      conProof true witnesses = true := by
  intro leaves witnesses conProof
  have hWitIds : witnesses.map (·.obligationId) = policy.obligations.map (·.id) := by
    simp only [witnesses, List.map_map]
    have hAttach : ∀ (xs : List QuorumObligation) (f : {x // x ∈ xs} → String),
        (∀ x, f x = x.1.id) → xs.attach.map f = xs.map (·.id) := by
      intro xs f hf
      induction xs with
      | nil => rfl
      | cons a rest ih =>
          simp only [List.attach_cons, List.map_cons, List.map_map, hf]
          congr 1
          exact ih (fun x => f ⟨x.1, List.mem_cons_of_mem a x.2⟩) (fun x => hf _)
    exact hAttach policy.obligations _ (fun _ => rfl)
  have hWitUniq : uniqueIds (witnesses.map (·.obligationId)) = true := by
    rw [hWitIds]
    exact (uniqueIds_iff_nodup _).mpr hObsNodup
  have hWitNodup : (witnesses.map (·.obligationId)).Nodup := by
    rw [hWitIds]
    exact hObsNodup
  have hConOk : checkQuorumConsistency H curLog.length (merkleHash H leaves)
      earlierLog.length (merkleHash H (earlierLog.map leafHash)) conProof true = some true := by
    unfold checkQuorumConsistency
    simp only [↓reduceIte]
    by_cases hTriv : earlierLog.length = 0 ∨ earlierLog.length = curLog.length
    · have hConNone : conProof = none := by simp only [conProof, hTriv, ↓reduceIte]
      rw [hConNone]
      rcases hTriv with hZero | hEqLen
      · have hNil : earlierLog = [] := List.eq_nil_of_length_eq_zero hZero
        subst hNil
        simp
      · have hLogEq : curLog = earlierLog := extends_eq_of_length_eq hExt hEqLen.symm
        subst hLogEq
        simp [leaves]
    · have hConSome : conProof = some (subproof H leaves earlierLog.length true) := by
        simp only [conProof, hTriv, ↓reduceIte]
      rw [hConSome]
      have hLe : earlierLog.length ≤ curLog.length := extends_length_le hExt
      have hPos : 0 < earlierLog.length := by omega
      have hLt : earlierLog.length < curLog.length := by omega
      rcases hExt with ⟨suffix, hApp⟩
      have hTakeLeaves : leaves.take earlierLog.length = earlierLog.map leafHash := by
        simp only [leaves, hApp, List.map_append]
        rw [List.take_left' (by simp)]
      have hBits : verifyConsistencyBits H earlierLog.length curLog.length
          (merkleHash H (earlierLog.map leafHash)) (merkleHash H leaves)
          (subproof H leaves earlierLog.length true) = true := by
        have hComp := verifyConsistencyBits_complete H leaves earlierLog.length hPos (by simpa [leaves] using hLt)
        rw [List.length_map, hTakeLeaves] at hComp
        exact hComp
      simp [hBits]
  have hCryptoAll : witnesses.all (fun w =>
      admitDisposition w.receipt.toSpec &&
      verifyInclusionBits H w.leaf w.idx curLog.length (merkleHash H leaves) w.incProof &&
      (w.receipt.candidateTree == bundleCandidateTree)) = true := by
    refine List.all_eq_true.mpr ?_
    intro w hw
    rcases List.mem_map.mp hw with ⟨⟨ob, hMem⟩, _, rfl⟩
    obtain ⟨hAdmit, hCand, _, _⟩ := hEntryOk ob hMem
    have hIdxMap : assign ob < leaves.length := by simpa [leaves] using hBound ob hMem
    have hIncRaw := verifyInclusionBits_complete H leaves (assign ob) hIdxMap
    have hLeafAt : leaves[assign ob]'hIdxMap =
        leafHash (curLog[assign ob]'(hBound ob hMem)) := by
      simp [leaves]
    have hLenLeaves : leaves.length = curLog.length := List.length_map ..
    rw [hLeafAt, hLenLeaves] at hIncRaw
    simp [hAdmit, hCand, hIncRaw]
  have hMatchEq : matchObligations witnesses policy.obligations =
      some (policy.obligations.attach.map (fun ⟨ob, hMem⟩ =>
        let idx := assign ob
        let e := curLog[idx]'(hBound ob hMem)
        (ob, ({ obligationId := ob.id
                runId := e.runId
                receipt := e.payload
                leaf := leafHash e
                idx := idx
                incProof := inclusionPath H leaves idx } : QuorumWitness D)))) := by
    have hGen : ∀ (obs : List QuorumObligation) (hSub : ∀ ob ∈ obs, ob ∈ policy.obligations),
        matchObligations witnesses obs =
          some (obs.attach.map (fun ⟨ob, hMem⟩ =>
            let hP := hSub ob hMem
            let idx := assign ob
            let e := curLog[idx]'(hBound ob hP)
            (ob, ({ obligationId := ob.id
                    runId := e.runId
                    receipt := e.payload
                    leaf := leafHash e
                    idx := idx
                    incProof := inclusionPath H leaves idx } : QuorumWitness D)))) := by
      intro obs hSub
      induction obs with
      | nil => rfl
      | cons ob rest ih =>
          have hP : ob ∈ policy.obligations := hSub ob (List.mem_cons_self ..)
          let wOb : QuorumWitness D :=
            { obligationId := ob.id
              runId := (curLog[assign ob]'(hBound ob hP)).runId
              receipt := (curLog[assign ob]'(hBound ob hP)).payload
              leaf := leafHash (curLog[assign ob]'(hBound ob hP))
              idx := assign ob
              incProof := inclusionPath H leaves (assign ob) }
          have hwIn : wOb ∈ witnesses := by
            refine List.mem_map.mpr ⟨⟨ob, hP⟩, List.mem_attach _ _, rfl⟩
          have hFind : findWitness witnesses ob.id = some wOb :=
            findWitness_of_mem_nodup hWitNodup hwIn
          have hTail := ih (fun o ho => hSub o (List.mem_cons_of_mem _ ho))
          simp [matchObligations, hFind, hTail, wOb]
    exact hGen policy.obligations (fun _ h => h)
  unfold verifyQuorumBundle
  have hObsEmpty : policy.obligations.isEmpty = false := by
    cases h : policy.obligations with
    | nil => exact False.elim (hObsNe h)
    | cons _ _ => rfl
  have hWitEmpty : witnesses.isEmpty = false := by
    cases h : policy.obligations with
    | nil => exact False.elim (hObsNe h)
    | cons _ _ => simp [witnesses, h]
  simp only [hObsEmpty, hWitEmpty, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    hWitUniq, Bool.not_true, hConOk, hCryptoAll, hMatchEq, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨by simp, hCandPin⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · refine List.all_eq_true.mpr ?_
    intro p hp
    rcases List.mem_map.mp hp with ⟨⟨ob, hMem⟩, _, rfl⟩
    exact (hEntryOk ob hMem).2.2.1
  · cases hSB : policy.requireSameBaseHead with
    | false => simp
    | true =>
        simp only [Bool.not_true, Bool.false_or]
        refine (allEqual_iff _).mpr ?_
        intro x hx y hy
        rcases List.mem_map.mp hx with ⟨p1, hp1, rfl⟩
        rcases List.mem_map.mp hy with ⟨p2, hp2, rfl⟩
        rcases List.mem_map.mp hp1 with ⟨⟨ob1, h1⟩, _, rfl⟩
        rcases List.mem_map.mp hp2 with ⟨⟨ob2, h2⟩, _, rfl⟩
        exact hSameBase hSB ob1 h1 ob2 h2
  · cases hSM : policy.requireSameManifest with
    | false => simp
    | true =>
        simp only [Bool.not_true, Bool.false_or]
        refine (allEqual_iff _).mpr ?_
        intro x hx y hy
        rcases List.mem_map.mp hx with ⟨p1, hp1, rfl⟩
        rcases List.mem_map.mp hy with ⟨p2, hp2, rfl⟩
        rcases List.mem_map.mp hp1 with ⟨⟨ob1, h1⟩, _, rfl⟩
        rcases List.mem_map.mp hp2 with ⟨⟨ob2, h2⟩, _, rfl⟩
        exact hSameMan hSM ob1 h1 ob2 h2
  · cases hDR : policy.requireDistinctRuns with
    | false => simp
    | true =>
        simp only [Bool.not_true, Bool.false_or]
        refine (uniqueIds_iff_nodup _).mpr ?_
        rw [List.map_map]
        exact hDistinct hDR
  · refine List.all_eq_true.mpr ?_
    intro p hp
    rcases List.mem_map.mp hp with ⟨⟨ob, hMem⟩, _, rfl⟩
    exact (hEntryOk ob hMem).2.2.2

end Merci.Ledger.Quorum
