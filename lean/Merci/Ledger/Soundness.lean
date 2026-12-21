import Merci.Ledger.Receipt
import Merci.Ledger.Protocol
import Merci.Ledger.Merkle

/-!
# End-to-end receipt ledger soundness

Composes the three standalone MerCI ledger theories (`Merci.Ledger.Receipt`,
`Merci.Ledger.Protocol`, and `Merci.Ledger.Merkle`) into end-to-end theorems:
- bit-level inclusion verification against an `AdmittedLog` guarantees receipt
  admission (`verifyInclusionBits_admits_receipt`) and, for `passed` receipts,
  non-empty all-executed traces with no skips
  (`verifyInclusionBits_passed_all_executed`),
- an executable contiguous multi-hop consistency chain verifier
  (`verifyConsistencyChain`) matching `src/ledger.rs::verify_consistency_chain`,
  proved to imply `Protocol.Extends` by transitivity even across non-power-of-two
  intermediate checkpoints (`verifyConsistencyChain_sound_extends`) and to
  preserve previously included receipts at identical leaf indices
  (`verifyConsistencyChain_preserves_receipt`),
- bit-level power-of-two consistency proof splicing completeness and soundness
  (`splice_pow2_verifyConsistencyBits_complete`,
  `splice_pow2_verifyConsistencyBits_sound_extends`),
- end-to-end disk commit and suffix-sync preservation of cryptographic
  consistency and receipt inclusion (`disk_commit_preserves_inclusion`,
  `sync_step_verifyConsistencyBits_and_inclusion`),
- executable self-contained offline audit bundle verification
  (`verifyAuditBundle`) matching `src/ledger.rs::verify_audit_bundle`, proved
  complete (`verifyAuditBundle_complete`) and sound for receipt admission,
  inclusion, append-only extension, and retroactive immutability
  (`verifyAuditBundle_sound`).

Every theorem is proved purely in Lean 4 core with zero external dependencies
and zero extra axioms.
-/

namespace Merci.Ledger.Soundness

open Merci.Ledger.Receipt
open Merci.Ledger.Protocol
open Merci.Ledger.Merkle

/-- A committed receipt log whose entries have unique `runId`s and satisfy
`Merci.Ledger.Receipt.admitDisposition`. -/
def AdmittedLog {Id : Type} (log : Log Id ReceiptSpec) : Prop :=
  UniqueRunIds log ∧ ∀ e ∈ log, admitDisposition e.payload = true

/-- One offline RFC 9162 consistency proof hop (`fromSize, fromRoot -> toSize, toRoot`). -/
structure ConsistencyHop (D : Type) where
  fromSize : Nat
  fromRoot : D
  toSize : Nat
  toRoot : D
  proof : List D
  deriving DecidableEq, Repr

/-- Recursive worker for [`verifyConsistencyChain`]: checks contiguous midpoint
heads and runs `verifyConsistencyBits` on every hop. -/
def verifyConsistencyChainAux {D : Type} [BEq D] (H : HashAlg D)
    (curSize : Nat) (curRoot : D) (targetSize : Nat) (targetRoot : D) :
    List (ConsistencyHop D) → Bool
  | [] => curSize == targetSize && curRoot == targetRoot
  | hop :: rest =>
      curSize == hop.fromSize &&
      curRoot == hop.fromRoot &&
      verifyConsistencyBits H hop.fromSize hop.toSize hop.fromRoot hop.toRoot hop.proof &&
      verifyConsistencyChainAux H hop.toSize hop.toRoot targetSize targetRoot rest

/-- Maximum number of hops accepted by [`verifyConsistencyChain`], matching
`merci::ledger::MAX_CONSISTENCY_CHAIN_HOPS`. -/
def maxConsistencyChainHops : Nat := 64

/-- Executable contiguous multi-hop consistency chain verifier matching
`src/ledger.rs::verify_consistency_chain`. Requires `1 <= hops.length <= 64`,
pinned start/end heads, contiguous intermediate heads, and valid RFC 9162
bit-level consistency proofs at every hop. -/
def verifyConsistencyChain {D : Type} [BEq D] (H : HashAlg D)
    (fromSize : Nat) (fromRoot : D) (toSize : Nat) (toRoot : D)
    (hops : List (ConsistencyHop D)) : Bool :=
  if hops.isEmpty || hops.length > maxConsistencyChainHops then
    false
  else
    verifyConsistencyChainAux H fromSize fromRoot toSize toRoot hops

/-- Bound enforcement: any chain exceeding `maxConsistencyChainHops` is
rejected by `verifyConsistencyChain`. -/
theorem verifyConsistencyChain_rejects_over_limit {D : Type} [BEq D] (H : HashAlg D)
    (fromSize : Nat) (fromRoot : D) (toSize : Nat) (toRoot : D)
    (hops : List (ConsistencyHop D))
    (hOver : maxConsistencyChainHops < hops.length) :
    verifyConsistencyChain H fromSize fromRoot toSize toRoot hops = false := by
  unfold verifyConsistencyChain
  have hGt : decide (hops.length > maxConsistencyChainHops) = true := by
    simp [hOver]
  simp [hGt]

/-- Witness relation linking each hop in `hops` to a committed sequence of logs
`[L_0, ..., L_k]` whose lengths and Merkle roots match the hop endpoints,
terminating at `endLog`. -/
def LogsMatchChain {Id Payload D : Type} (H : HashAlg D)
    (leafHash : Entry Id Payload → D)
    (endLog : Log Id Payload) :
    List (ConsistencyHop D) → List (Log Id Payload) → Prop
  | [], [l] => l = endLog
  | h :: hs, l1 :: l2 :: ls =>
      h.fromSize = l1.length ∧
      h.fromRoot = merkleHash H (l1.map leafHash) ∧
      h.toSize = l2.length ∧
      h.toRoot = merkleHash H (l2.map leafHash) ∧
      LogsMatchChain H leafHash endLog hs (l2 :: ls)
  | _, _ => False

private theorem idx_lt_of_verifyInclusionBits {D : Type} [BEq D] [LawfulBEq D]
    (H : HashAlg D) (leaf : D) (idx size : Nat) (root : D) (proof : List D)
    (hVer : verifyInclusionBits H leaf idx size root proof = true) :
    idx < size := by
  unfold verifyInclusionBits at hVer
  by_cases hBad : size = 0 ∨ size ≤ idx
  · rcases hBad with rfl | hGe
    · simp at hVer
    · have hCond : (size == 0 || decide (idx ≥ size)) = true := by
        have : decide (idx ≥ size) = true := by simp [hGe]
        simp [this]
      rw [hCond] at hVer
      simp at hVer
  · omega

/-- Bit-level inclusion soundness for an `AdmittedLog`: any entry accepted by
`verifyInclusionBits` against the committed Merkle root is at `log[idx]` and
satisfies `admitDisposition`. -/
theorem verifyInclusionBits_admits_receipt {Id D : Type} [BEq D] [LawfulBEq D]
    (H : HashAlg D)
    (leafHash : Entry Id ReceiptSpec → D)
    (hCF : CollisionFree H (fun d => ∃ e, leafHash e = d))
    (hLeafInj : ∀ {e1 e2}, leafHash e1 = leafHash e2 → e1 = e2)
    (log : Log Id ReceiptSpec)
    (hAdmitLog : AdmittedLog log)
    (entry : Entry Id ReceiptSpec) (idx : Nat) (proof : List D)
    (hVer : verifyInclusionBits H (leafHash entry) idx log.length
      (merkleHash H (log.map leafHash)) proof = true) :
    ∃ hIdx : idx < log.length,
      entry = log[idx]'hIdx ∧ admitDisposition entry.payload = true := by
  have hIdx : idx < log.length :=
    idx_lt_of_verifyInclusionBits H (leafHash entry) idx log.length
      (merkleHash H (log.map leafHash)) proof hVer
  have hIdxMap : idx < (log.map leafHash).length := by simpa using hIdx
  have hLeafEq : leafHash entry = (log.map leafHash)[idx]'hIdxMap :=
    verifyInclusionBits_sound H (fun d => ∃ e, leafHash e = d) hCF
      (log.map leafHash) (leafHash entry) idx proof hIdxMap (by simpa using hVer)
  rw [List.getElem_map] at hLeafEq
  have hEntryEq : entry = log[idx]'hIdx := hLeafInj hLeafEq
  have hMem : log[idx]'hIdx ∈ log := List.getElem_mem hIdx
  refine ⟨hIdx, hEntryEq, ?_⟩
  rw [hEntryEq]
  exact hAdmitLog.2 (log[idx]'hIdx) hMem

/-- End-to-end `passed` receipt guarantee: if `verifyInclusionBits` accepts an
entry against an `AdmittedLog` root and the entry claims `.passed`, its trace
is non-empty, both skip flags are false, and every recorded step executed. -/
theorem verifyInclusionBits_passed_all_executed {Id D : Type} [BEq D] [LawfulBEq D]
    (H : HashAlg D)
    (leafHash : Entry Id ReceiptSpec → D)
    (hCF : CollisionFree H (fun d => ∃ e, leafHash e = d))
    (hLeafInj : ∀ {e1 e2}, leafHash e1 = leafHash e2 → e1 = e2)
    (log : Log Id ReceiptSpec)
    (hAdmitLog : AdmittedLog log)
    (entry : Entry Id ReceiptSpec) (idx : Nat) (proof : List D)
    (hVer : verifyInclusionBits H (leafHash entry) idx log.length
      (merkleHash H (log.map leafHash)) proof = true)
    (hPassed : entry.payload.result = .passed) :
    entry.payload.steps ≠ [] ∧
      entry.payload.skipLean = false ∧
      entry.payload.skipCacheGet = false ∧
      ∀ s ∈ entry.payload.steps, s = .executed := by
  obtain ⟨_, _, hAdmit⟩ :=
    verifyInclusionBits_admits_receipt H leafHash hCF hLeafInj log hAdmitLog entry idx proof hVer
  exact (admit_passed_iff entry.payload hPassed).mp hAdmit

private theorem verifyConsistencyChainAux_sound_extends {Id Payload D : Type} [BEq D] [LawfulBEq D]
    (H : HashAlg D)
    (leafHash : Entry Id Payload → D)
    (hCF : CollisionFree H (fun d => ∃ e, leafHash e = d))
    (hLeafInj : ∀ {e1 e2}, leafHash e1 = leafHash e2 → e1 = e2)
    (endLog : Log Id Payload)
    (hops : List (ConsistencyHop D))
    (logs : List (Log Id Payload))
    (startLog : Log Id Payload)
    (hLogsHead : logs = startLog :: logs.tail)
    (hMatch : LogsMatchChain H leafHash endLog hops logs)
    (hVer : verifyConsistencyChainAux H startLog.length (merkleHash H (startLog.map leafHash))
      endLog.length (merkleHash H (endLog.map leafHash)) hops = true) :
    Extends startLog endLog := by
  induction hops generalizing logs startLog with
  | nil =>
      cases logs with
      | nil => cases hLogsHead
      | cons l rest =>
          cases rest with
          | nil =>
              injection hLogsHead with hEqStart _
              subst hEqStart
              have hEqEnd : l = endLog := hMatch
              subst hEqEnd
              exact extends_refl l
          | cons _ _ =>
              cases hMatch
  | cons hop rest ih =>
      cases logs with
      | nil => cases hLogsHead
      | cons l1 tail1 =>
          cases tail1 with
          | nil => cases hMatch
          | cons l2 ls =>
              injection hLogsHead with hEqStart _
              subst hEqStart
              rcases hMatch with ⟨hFromSz, hFromRt, hToSz, hToRt, hMatchTail⟩
              unfold verifyConsistencyChainAux at hVer
              simp only [Bool.and_eq_true, beq_iff_eq] at hVer
              rcases hVer with ⟨⟨⟨_, _⟩, hHopBits⟩, hTailVer⟩
              rw [hFromSz, hFromRt, hToSz, hToRt] at hHopBits
              rw [hToSz, hToRt] at hTailVer
              have hStepExt : Extends l1 l2 :=
                verifyConsistencyBits_sound_extends H leafHash hCF hLeafInj l1 l2 hop.proof hHopBits
              have hRestExt : Extends l2 endLog :=
                ih (l2 :: ls) l2 rfl hMatchTail hTailVer
              exact extends_trans hStepExt hRestExt

/-- Multi-hop consistency chain soundness: any non-empty verified consistency
chain from `startLog` to `endLog` implies `Protocol.Extends startLog endLog`
and strict growth `startLog.length < endLog.length`, even when intermediate
checkpoint sizes are not powers of two. -/
theorem verifyConsistencyChain_sound_extends {Id Payload D : Type} [BEq D] [LawfulBEq D]
    (H : HashAlg D)
    (leafHash : Entry Id Payload → D)
    (hCF : CollisionFree H (fun d => ∃ e, leafHash e = d))
    (hLeafInj : ∀ {e1 e2}, leafHash e1 = leafHash e2 → e1 = e2)
    (startLog endLog : Log Id Payload)
    (hops : List (ConsistencyHop D))
    (restLogs : List (Log Id Payload))
    (hMatch : LogsMatchChain H leafHash endLog hops (startLog :: restLogs))
    (hVer : verifyConsistencyChain H startLog.length (merkleHash H (startLog.map leafHash))
      endLog.length (merkleHash H (endLog.map leafHash)) hops = true) :
    Extends startLog endLog ∧ startLog.length < endLog.length := by
  cases hops with
  | nil =>
      simp [verifyConsistencyChain] at hVer
  | cons hop rest =>
      cases restLogs with
      | nil => cases hMatch
      | cons l2 ls =>
          have hAux : verifyConsistencyChainAux H startLog.length
              (merkleHash H (startLog.map leafHash))
              endLog.length (merkleHash H (endLog.map leafHash)) (hop :: rest) = true := by
            unfold verifyConsistencyChain at hVer
            simp at hVer
            exact hVer.2
          have hExt : Extends startLog endLog :=
            verifyConsistencyChainAux_sound_extends H leafHash hCF hLeafInj endLog
              (hop :: rest) (startLog :: l2 :: ls) startLog rfl hMatch hAux
          rcases hMatch with ⟨hFromSz, hFromRt, hToSz, hToRt, hMatchTail⟩
          unfold verifyConsistencyChainAux at hAux
          simp only [Bool.and_eq_true, beq_iff_eq] at hAux
          rcases hAux with ⟨⟨⟨_, _⟩, hHopBits⟩, hTailVer⟩
          rw [hFromSz, hFromRt, hToSz, hToRt] at hHopBits
          rw [hToSz, hToRt] at hTailVer
          have hStepLt : startLog.length < l2.length :=
            ((verifyConsistencyBits_iff_evalConsistency H startLog.length l2.length
              (merkleHash H (startLog.map leafHash))
              (merkleHash H (l2.map leafHash)) hop.proof).mp hHopBits).1
          have hRestExt : Extends l2 endLog :=
            verifyConsistencyChainAux_sound_extends H leafHash hCF hLeafInj endLog
              rest (l2 :: ls) l2 rfl hMatchTail hTailVer
          have hRestLe : l2.length ≤ endLog.length := extends_length_le hRestExt
          exact ⟨hExt, Nat.lt_of_lt_of_le hStepLt hRestLe⟩

/-- Historical receipt persistence across multi-hop consistency chains: if an
entry passes `verifyInclusionBits` against an earlier checkpoint `startLog` and
a verified consistency chain connects `startLog` to an `AdmittedLog` `endLog`,
then the exact same entry remains at index `idx` in `endLog`, is admitted, and
has a valid bit-level inclusion proof against `endLog`. -/
theorem verifyConsistencyChain_preserves_receipt {Id D : Type} [BEq D] [LawfulBEq D]
    (H : HashAlg D)
    (leafHash : Entry Id ReceiptSpec → D)
    (hCF : CollisionFree H (fun d => ∃ e, leafHash e = d))
    (hLeafInj : ∀ {e1 e2}, leafHash e1 = leafHash e2 → e1 = e2)
    (startLog endLog : Log Id ReceiptSpec)
    (hAdmitEnd : AdmittedLog endLog)
    (hops : List (ConsistencyHop D))
    (restLogs : List (Log Id ReceiptSpec))
    (hMatch : LogsMatchChain H leafHash endLog hops (startLog :: restLogs))
    (hChain : verifyConsistencyChain H startLog.length (merkleHash H (startLog.map leafHash))
      endLog.length (merkleHash H (endLog.map leafHash)) hops = true)
    (entry : Entry Id ReceiptSpec) (idx : Nat) (incProof : List D)
    (hInc : verifyInclusionBits H (leafHash entry) idx startLog.length
      (merkleHash H (startLog.map leafHash)) incProof = true) :
    ∃ hIdxEnd : idx < endLog.length,
      endLog[idx]'hIdxEnd = entry ∧
      admitDisposition entry.payload = true ∧
      verifyInclusionBits H (leafHash entry) idx endLog.length
        (merkleHash H (endLog.map leafHash))
        (inclusionPath H (endLog.map leafHash) idx) = true := by
  have hIdxStart : idx < startLog.length :=
    idx_lt_of_verifyInclusionBits H (leafHash entry) idx startLog.length
      (merkleHash H (startLog.map leafHash)) incProof hInc
  have hIdxStartMap : idx < (startLog.map leafHash).length := by simpa using hIdxStart
  have hLeafEq : leafHash entry = (startLog.map leafHash)[idx]'hIdxStartMap :=
    verifyInclusionBits_sound H (fun d => ∃ e, leafHash e = d) hCF
      (startLog.map leafHash) (leafHash entry) idx incProof hIdxStartMap (by simpa using hInc)
  rw [List.getElem_map] at hLeafEq
  have hEntryStart : entry = startLog[idx]'hIdxStart := hLeafInj hLeafEq
  obtain ⟨hExt, _⟩ :=
    verifyConsistencyChain_sound_extends H leafHash hCF hLeafInj
      startLog endLog hops restLogs hMatch hChain
  rcases hExt with ⟨suffix, hEndEq⟩
  have hIdxEnd : idx < endLog.length := by
    rw [hEndEq, List.length_append]
    omega
  have hEndElem : endLog[idx]'hIdxEnd = entry := by
    subst hEndEq
    rw [List.getElem_append_left hIdxStart]
    exact hEntryStart.symm
  have hAdmitEntry : admitDisposition entry.payload = true := by
    rw [← hEndElem]
    exact hAdmitEnd.2 (endLog[idx]'hIdxEnd) (List.getElem_mem hIdxEnd)
  have hIdxEndMap : idx < (endLog.map leafHash).length := by simpa using hIdxEnd
  have hIncEnd : verifyInclusionBits H ((endLog.map leafHash)[idx]'hIdxEndMap) idx
      (endLog.map leafHash).length (merkleHash H (endLog.map leafHash))
      (inclusionPath H (endLog.map leafHash) idx) = true :=
    verifyInclusionBits_complete H (endLog.map leafHash) idx hIdxEndMap
  rw [List.getElem_map, hEndElem, List.length_map] at hIncEnd
  exact ⟨hIdxEnd, hEndElem, hAdmitEntry, hIncEnd⟩

/-- Bit-level power-of-two splicing completeness: concatenating the minimal
RFC 9162 proofs for `m -> k` and `k -> xs.length` (with `0 < m < k < xs.length`
and `IsPow2 k`) produces a proof accepted by `verifyConsistencyBits` and by the
2-hop `verifyConsistencyChain`. -/
theorem splice_pow2_verifyConsistencyBits_complete {D : Type} [BEq D] [LawfulBEq D]
    (H : HashAlg D) (xs : List D) (m k : Nat)
    (hmPos : 0 < m) (hmk : m < k) (hkn : k < xs.length) (hPow : IsPow2 k) :
    let p1 := subproof H (xs.take k) m true
    let p2 := subproof H xs k true
    let rM := merkleHash H (xs.take m)
    let rK := merkleHash H (xs.take k)
    let rN := merkleHash H xs
    verifyConsistencyBits H m xs.length rM rN (p1 ++ p2) = true ∧
      verifyConsistencyChain H m rM xs.length rN
        [⟨m, rM, k, rK, p1⟩, ⟨k, rK, xs.length, rN, p2⟩] = true := by
  have hSplice : subproof H (xs.take k) m true ++ subproof H xs k true = subproof H xs m true :=
    consistency_splice_pow2 H xs m k hmPos hmk hkn hPow
  have hDirect : verifyConsistencyBits H m xs.length
      (merkleHash H (xs.take m)) (merkleHash H xs) (subproof H xs m true) = true :=
    verifyConsistencyBits_complete H xs m hmPos (Nat.lt_trans hmk hkn)
  have hLenTake : (xs.take k).length = k := by
    simp [List.length_take]
    omega
  have hTakeTake : (xs.take k).take m = xs.take m := by
    rw [List.take_take]
    simp [Nat.min_eq_left (Nat.le_of_lt hmk)]
  have hHop1 : verifyConsistencyBits H m k
      (merkleHash H (xs.take m)) (merkleHash H (xs.take k))
      (subproof H (xs.take k) m true) = true := by
    have h := verifyConsistencyBits_complete H (xs.take k) m hmPos (by omega)
    rw [hLenTake, hTakeTake] at h
    exact h
  have hHop2 : verifyConsistencyBits H k xs.length
      (merkleHash H (xs.take k)) (merkleHash H xs)
      (subproof H xs k true) = true :=
    verifyConsistencyBits_complete H xs k (Nat.lt_trans hmPos hmk) hkn
  refine ⟨?_, ?_⟩
  · rw [hSplice]
    exact hDirect
  · simp [verifyConsistencyChain, verifyConsistencyChainAux, maxConsistencyChainHops, hHop1, hHop2]

/-- Bit-level soundness of spliced consistency proofs: any concatenated proof
`p1 ++ p2` accepted by `verifyConsistencyBits` between `oldLog` and `newLog`
implies `Protocol.Extends oldLog newLog`. -/
theorem splice_pow2_verifyConsistencyBits_sound_extends {Id Payload D : Type} [BEq D] [LawfulBEq D]
    (H : HashAlg D)
    (leafHash : Entry Id Payload → D)
    (hCF : CollisionFree H (fun d => ∃ e, leafHash e = d))
    (hLeafInj : ∀ {e1 e2}, leafHash e1 = leafHash e2 → e1 = e2)
    (oldLog newLog : Log Id Payload)
    (p1 p2 : List D)
    (hVer : verifyConsistencyBits H oldLog.length newLog.length
      (merkleHash H (oldLog.map leafHash)) (merkleHash H (newLog.map leafHash))
      (p1 ++ p2) = true) :
    Extends oldLog newLog :=
  verifyConsistencyBits_sound_extends H leafHash hCF hLeafInj oldLog newLog (p1 ++ p2) hVer

/-- End-to-end atomic disk commit bridge: appending a fresh admitted receipt to
a valid on-disk `AdmittedLog` via `publishNextGen -> swingHead -> reclaimPrevGen`
produces a valid `AdmittedLog`, emits a bit-level consistency proof when
`oldLog` is non-empty, and preserves every previously verified inclusion proof
at its exact leaf index. -/
theorem disk_commit_preserves_inclusion {Id D : Type} [BEq D] [LawfulBEq D]
    (H : HashAlg D)
    (leafHash : Entry Id ReceiptSpec → D)
    (hCF : CollisionFree H (fun d => ∃ e, leafHash e = d))
    (hLeafInj : ∀ {e1 e2}, leafHash e1 = leafHash e2 → e1 = e2)
    (s : DiskState Id ReceiptSpec)
    (oldLog : Log Id ReceiptSpec)
    (newEntry : Entry Id ReceiptSpec)
    (hGen : s.generations s.committedSize = some oldLog)
    (hLen : oldLog.length = s.committedSize)
    (hAdmitOld : AdmittedLog oldLog)
    (hAdmitNew : admitDisposition newEntry.payload = true)
    (hFresh : newEntry.runId ∉ oldLog.map Entry.runId) :
    let nextLog := oldLog ++ [newEntry]
    let s3 := reclaimPrevGen (swingHead (publishNextGen s nextLog)) s.committedSize
    activeLog s3 = some nextLog ∧
      ValidDisk s3 ∧
      AdmittedLog nextLog ∧
      (0 < oldLog.length →
        verifyConsistencyBits H oldLog.length nextLog.length
          (merkleHash H (oldLog.map leafHash))
          (merkleHash H (nextLog.map leafHash))
          (subproof H (nextLog.map leafHash) oldLog.length true) = true) ∧
      (∀ (entry : Entry Id ReceiptSpec) (idx : Nat) (proof : List D),
        verifyInclusionBits H (leafHash entry) idx oldLog.length
          (merkleHash H (oldLog.map leafHash)) proof = true →
        ∃ hIdxNew : idx < nextLog.length,
          nextLog[idx]'hIdxNew = entry ∧ admitDisposition entry.payload = true) := by
  obtain ⟨_, _, hExt, hActive3, hValid3⟩ :=
    head_swing_commits_and_extends s oldLog newEntry hGen hLen hAdmitOld.1 hFresh
  obtain ⟨hUniqNext, _, _⟩ :=
    append_preserves_unique_and_extends oldLog newEntry hAdmitOld.1 hFresh
  have hAdmitNext : AdmittedLog (oldLog ++ [newEntry]) := by
    refine ⟨hUniqNext, ?_⟩
    intro e he
    simp only [List.mem_append, List.mem_singleton] at he
    rcases he with hOld | rfl
    · exact hAdmitOld.2 e hOld
    · exact hAdmitNew
  refine ⟨hActive3, hValid3, hAdmitNext, ?_, ?_⟩
  · intro hPos
    have hNextLen : (oldLog ++ [newEntry]).length = oldLog.length + 1 := by simp
    have hMapTake : ((oldLog ++ [newEntry]).map leafHash).take oldLog.length =
        oldLog.map leafHash := by
      rw [List.map_append, List.take_left' (by simp)]
    have hCom := verifyConsistencyBits_complete H ((oldLog ++ [newEntry]).map leafHash)
      oldLog.length hPos (by simp)
    rw [List.length_map, hMapTake] at hCom
    exact hCom
  · intro entry idx proof hInc
    obtain ⟨hIdxOld, hEntryEq, hAdmitE⟩ :=
      verifyInclusionBits_admits_receipt H leafHash hCF hLeafInj oldLog hAdmitOld
        entry idx proof hInc
    have hIdxNew : idx < (oldLog ++ [newEntry]).length := by
      simp
      omega
    refine ⟨hIdxNew, ?_, hAdmitE⟩
    rw [List.getElem_append_left hIdxOld]
    exact hEntryEq.symm

/-- End-to-end atomic suffix sync bridge: syncing a non-empty valid `dst` from
an extending `AdmittedLog` `srcLog` atomically commits `srcLog`, produces a
verified bit-level consistency proof from `dstLog` to `srcLog`, and preserves
every entry included in `dstLog` at its exact leaf index in the synced log. -/
theorem sync_step_verifyConsistencyBits_and_inclusion {Id D : Type} [BEq D] [LawfulBEq D]
    (H : HashAlg D)
    (leafHash : Entry Id ReceiptSpec → D)
    (hCF : CollisionFree H (fun d => ∃ e, leafHash e = d))
    (hLeafInj : ∀ {e1 e2}, leafHash e1 = leafHash e2 → e1 = e2)
    (dst : DiskState Id ReceiptSpec)
    (dstLog srcLog : Log Id ReceiptSpec)
    (hGen : dst.generations dst.committedSize = some dstLog)
    (hLenDst : dstLog.length = dst.committedSize)
    (hAdmitDst : AdmittedLog dstLog)
    (hAdmitSrc : AdmittedLog srcLog)
    (hExt : Extends dstLog srcLog)
    (hPosDst : 0 < dstLog.length)
    (hStrict : dstLog.length < srcLog.length) :
    let s0 := cleanupOrphans dst
    let s1 := publishGenAt s0 srcLog.length srcLog
    let s2 := swingHeadTo s1 srcLog.length
    let s3 := reclaimPrevGen s2 dst.committedSize
    activeLog s3 = some srcLog ∧
      ValidDisk s3 ∧
      verifyConsistencyBits H dstLog.length srcLog.length
        (merkleHash H (dstLog.map leafHash))
        (merkleHash H (srcLog.map leafHash))
        (subproof H (srcLog.map leafHash) dstLog.length true) = true ∧
      (∀ (entry : Entry Id ReceiptSpec) (idx : Nat) (proof : List D),
        verifyInclusionBits H (leafHash entry) idx dstLog.length
          (merkleHash H (dstLog.map leafHash)) proof = true →
        ∃ hIdxSrc : idx < srcLog.length,
          srcLog[idx]'hIdxSrc = entry ∧ admitDisposition entry.payload = true) := by
  obtain ⟨_, _, _, _, _, hActive3, hValid3⟩ :=
    sync_step_sound dst dstLog srcLog hGen hLenDst hAdmitDst.1 hExt hStrict hAdmitSrc.1
  rcases hExt with ⟨suffix, hSrcEq⟩
  have hMapTake : (srcLog.map leafHash).take dstLog.length = dstLog.map leafHash := by
    rw [hSrcEq, List.map_append, List.take_left' (by simp)]
  have hCon : verifyConsistencyBits H dstLog.length srcLog.length
      (merkleHash H (dstLog.map leafHash))
      (merkleHash H (srcLog.map leafHash))
      (subproof H (srcLog.map leafHash) dstLog.length true) = true := by
    have hCom := verifyConsistencyBits_complete H (srcLog.map leafHash)
      dstLog.length hPosDst (by simpa using hStrict)
    rw [List.length_map, hMapTake] at hCom
    exact hCom
  refine ⟨hActive3, hValid3, hCon, ?_⟩
  intro entry idx proof hInc
  obtain ⟨hIdxDst, hEntryEq, hAdmitE⟩ :=
    verifyInclusionBits_admits_receipt H leafHash hCF hLeafInj dstLog hAdmitDst
      entry idx proof hInc
  have hIdxSrc : idx < srcLog.length := Nat.lt_trans hIdxDst hStrict
  refine ⟨hIdxSrc, ?_, hAdmitE⟩
  have hElem : srcLog[idx]'hIdxSrc = dstLog[idx]'hIdxDst := by
    subst hSrcEq
    exact List.getElem_append_left hIdxDst
  rw [hElem]
  exact hEntryEq.symm

/-- Executable offline audit bundle verifier matching
`src/ledger.rs::verify_audit_bundle` with an earlier checkpoint pinned:
admits the embedded receipt disposition, checks RFC 9162 bit-level inclusion
against `(curSize, curRoot)`, and verifies append-only extension from
`(earlierSize, earlierRoot)` (trivially for empty genesis `earlierSize = 0`
with empty root, by root equality when `earlierSize = curSize`, or via
`verifyConsistencyBits` when `conProof = some cp`). -/
def verifyAuditBundle {D : Type} [BEq D] (H : HashAlg D)
    (r : ReceiptSpec) (leaf : D) (idx curSize : Nat) (curRoot : D) (incProof : List D)
    (earlierSize : Nat) (earlierRoot : D) (conProof : Option (List D)) : Bool :=
  admitDisposition r &&
  verifyInclusionBits H leaf idx curSize curRoot incProof &&
  match conProof with
  | some cp => verifyConsistencyBits H earlierSize curSize earlierRoot curRoot cp
  | none =>
      (earlierSize == 0 && earlierRoot == H.empty) ||
      (earlierSize == curSize && earlierRoot == curRoot)

private theorem list_map_injective {α β : Type} {f : α → β}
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

/-- End-to-end offline audit bundle soundness: acceptance by
`verifyAuditBundle` proves receipt admission, exact inclusion at `curLog[idx]`,
`Protocol.Extends earlierLog curLog`, and retroactive immutability
(`earlierLog[idx] = entry` whenever `idx < earlierLog.length`). -/
theorem verifyAuditBundle_sound {Id D : Type} [BEq D] [LawfulBEq D]
    (H : HashAlg D)
    (leafHash : Entry Id ReceiptSpec → D)
    (hCF : CollisionFree H (fun d => ∃ e, leafHash e = d))
    (hLeafInj : ∀ {e1 e2}, leafHash e1 = leafHash e2 → e1 = e2)
    (earlierLog curLog : Log Id ReceiptSpec)
    (entry : Entry Id ReceiptSpec) (idx : Nat)
    (incProof : List D) (conProof : Option (List D))
    (hVer : verifyAuditBundle H entry.payload (leafHash entry) idx curLog.length
      (merkleHash H (curLog.map leafHash)) incProof
      earlierLog.length (merkleHash H (earlierLog.map leafHash)) conProof = true) :
    ∃ hIdx : idx < curLog.length,
      admitDisposition entry.payload = true ∧
      entry = curLog[idx]'hIdx ∧
      Extends earlierLog curLog ∧
      (∀ hEarly : idx < earlierLog.length, earlierLog[idx]'hEarly = entry) := by
  unfold verifyAuditBundle at hVer
  simp only [Bool.and_eq_true] at hVer
  rcases hVer with ⟨⟨hAdmit, hInc⟩, hCon⟩
  have hIdx : idx < curLog.length :=
    idx_lt_of_verifyInclusionBits H (leafHash entry) idx curLog.length
      (merkleHash H (curLog.map leafHash)) incProof hInc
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
        · have hMapEq : earlierLog.map leafHash = curLog.map leafHash :=
            merkleHash_injective H (fun d => ∃ e, leafHash e = d) hCF
              (earlierLog.map leafHash) (curLog.map leafHash)
              (by intro d hd; rcases List.mem_map.mp hd with ⟨e, _, rfl⟩; exact ⟨e, rfl⟩)
              (by intro d hd; rcases List.mem_map.mp hd with ⟨e, _, rfl⟩; exact ⟨e, rfl⟩)
              hRootEq
          have hLogEq : earlierLog = curLog := list_map_injective hLeafInj hMapEq
          subst hLogEq
          exact extends_refl earlierLog
  refine ⟨hIdx, hAdmit, hEntryEq, hExt, ?_⟩
  intro hEarly
  rcases hExt with ⟨suffix, hCurEq⟩
  have hElem : curLog[idx]'hIdx = earlierLog[idx]'hEarly := by
    subst hCurEq
    exact List.getElem_append_left hEarly
  rw [← hElem, ← hEntryEq]

/-- Offline audit bundle completeness: for any admitted entry in `curLog` and
any prefix `earlierLog` (`Extends earlierLog curLog`), the exported inclusion
and optional consistency proofs are accepted by `verifyAuditBundle`. -/
theorem verifyAuditBundle_complete {Id D : Type} [BEq D] [LawfulBEq D]
    (H : HashAlg D)
    (leafHash : Entry Id ReceiptSpec → D)
    (earlierLog curLog : Log Id ReceiptSpec)
    (hExt : Extends earlierLog curLog)
    (idx : Nat) (hIdx : idx < curLog.length)
    (hAdmit : admitDisposition (curLog[idx]'hIdx).payload = true) :
    let entry := curLog[idx]'hIdx
    let incProof := inclusionPath H (curLog.map leafHash) idx
    let conProof : Option (List D) :=
      if earlierLog.length = 0 ∨ earlierLog.length = curLog.length then
        none
      else
        some (subproof H (curLog.map leafHash) earlierLog.length true)
    verifyAuditBundle H entry.payload (leafHash entry) idx curLog.length
      (merkleHash H (curLog.map leafHash)) incProof
      earlierLog.length (merkleHash H (earlierLog.map leafHash)) conProof = true := by
  have hIdxMap : idx < (curLog.map leafHash).length := by simpa using hIdx
  have hInc : verifyInclusionBits H (leafHash (curLog[idx]'hIdx)) idx curLog.length
      (merkleHash H (curLog.map leafHash)) (inclusionPath H (curLog.map leafHash) idx) = true := by
    have hCom := verifyInclusionBits_complete H (curLog.map leafHash) idx hIdxMap
    simpa [List.getElem_map] using hCom
  unfold verifyAuditBundle
  simp only [hAdmit, hInc, Bool.and_self, Bool.true_and]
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

end Merci.Ledger.Soundness
