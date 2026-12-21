import Merci.Ledger.Receipt
import Merci.Ledger.Protocol
import Merci.Ledger.Merkle
import Merci.Ledger.Soundness

/-!
# Multi-checkpoint gossip linearity and split-view soundness

Formalizes the offline multi-checkpoint gossip auditor in
`src/ledger/gossip.rs` (`audit_gossip`) and proves six end-to-end theorems:

- `same_size_root_conflict_implies_distinct_logs`: under collision freedom and
  injective leaf hashing, two equal-length logs with distinct Merkle roots are
  distinct and neither can extend the other.
- `conflict_rejects_gossip`: any timeline containing two checkpoints with the
  same size and distinct roots is rejected by `auditGossipLinear`.
- `proof_endpoint_conflict_rejects_gossip`: any proof endpoint conflicting with
  a checkpoint in `timeline` at the same size is rejected by `auditGossipLinear`.
- `timelineLinked_all_pairs_extend`: Gossip Linearity Theorem: if
  `auditGossipLinear` accepts a timeline and proof set, then for ALL indices
  `i ≤ j`, `Protocol.Extends logs[i] logs[j]`.
- `timelineLinked_preserves_all_receipts`: Gossip Retroactive Immutability:
  any receipt accepted by `verifyInclusionBits` at any earlier checkpoint
  `logs[i]` remains identically at the same index in every later checkpoint
  `logs[j]` (`i ≤ j`) with a valid bit-level inclusion proof.
- `auditGossipLinear_complete`: any strictly growing committed chain of logs
  with exported RFC 9162 `subproof`s is accepted by `auditGossipLinear`.
- `fork_cannot_share_linked_timeline`: two distinct equal-length logs cannot
  both appear in any timeline accepted by `auditGossipLinear`.

Every theorem is proved purely in Lean 4 core with zero external dependencies
and zero extra axioms.
-/

namespace Merci.Ledger.Gossip

open Merci.Ledger.Receipt
open Merci.Ledger.Protocol
open Merci.Ledger.Merkle
open Merci.Ledger.Soundness

/-- One observed tree head checkpoint `(size, root)`. -/
structure Checkpoint (D : Type) where
  size : Nat
  root : D
  deriving DecidableEq, Repr

/-- Detects whether any two checkpoints in `nodes` share the same size with
distinct Merkle roots (split-view equivocation). -/
def hasConflict {D : Type} [BEq D] : List (Checkpoint D) → Bool
  | [] => false
  | c :: rest =>
      rest.any (fun d => d.size == c.size && !(d.root == c.root)) ||
      hasConflict rest

/-- Checks whether a direct verified RFC 9162 consistency proof (or trivial
empty-genesis prefix) links checkpoint `a` to checkpoint `b`. -/
def hasEdge {D : Type} [BEq D] (H : HashAlg D)
    (proofs : List (ConsistencyHop D)) (a b : Checkpoint D) : Bool :=
  (a.size == 0 && a.root == H.empty) ||
  proofs.any (fun p =>
    p.fromSize == a.size && p.fromRoot == a.root &&
    p.toSize == b.size && p.toRoot == b.root)

/-- Checks that `timeline` has strictly ascending tree sizes and every adjacent
pair is linked by `hasEdge`. -/
def timelineLinked {D : Type} [BEq D] (H : HashAlg D)
    (proofs : List (ConsistencyHop D)) : List (Checkpoint D) → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest =>
      decide (a.size < b.size) &&
      hasEdge H proofs a b &&
      timelineLinked H proofs (b :: rest)

/-- Checks that every consistency proof bundle in `proofs` passes RFC 9162
bit-level verification. -/
def allProofsValid {D : Type} [BEq D] (H : HashAlg D)
    (proofs : List (ConsistencyHop D)) : Bool :=
  proofs.all (fun p =>
    verifyConsistencyBits H p.fromSize p.toSize p.fromRoot p.toRoot p.proof)

/-- Extracts all `(fromSize, fromRoot)` and `(toSize, toRoot)` checkpoint
endpoints from `proofs`. -/
def proofEndpoints {D : Type} (proofs : List (ConsistencyHop D)) : List (Checkpoint D) :=
  proofs.flatMap fun p => [⟨p.fromSize, p.fromRoot⟩, ⟨p.toSize, p.toRoot⟩]

/-- Executable multi-checkpoint gossip linearizability verifier matching
`src/ledger/gossip.rs::audit_gossip` returning `GossipVerdict::Consistent`:
requires zero same-size conflicts across both `timeline` and all proof
endpoints, requires `timeline` to cover every proof endpoint (complete canonical
union), requires every proof to pass RFC 9162 bit-level verification, and
requires every adjacent timeline interval to be linked. -/
def auditGossipLinear {D : Type} [BEq D] (H : HashAlg D)
    (proofs : List (ConsistencyHop D)) (timeline : List (Checkpoint D)) : Bool :=
  !hasConflict (timeline ++ proofEndpoints proofs) &&
  (proofEndpoints proofs).all (fun ep =>
    timeline.any (fun c => c.size == ep.size && c.root == ep.root)) &&
  allProofsValid H proofs &&
  timelineLinked H proofs timeline

/-- Witness relation linking each checkpoint in `timeline` to a committed log
whose length and Merkle root match that checkpoint. -/
def LogsMatchTimeline {Id Payload D : Type} (H : HashAlg D)
    (leafHash : Entry Id Payload → D) :
    List (Checkpoint D) → List (Log Id Payload) → Prop
  | [], [] => True
  | c :: cs, l :: ls =>
      c.size = l.length ∧
      c.root = merkleHash H (l.map leafHash) ∧
      LogsMatchTimeline H leafHash cs ls
  | _, _ => False

/-- Same-size Merkle root conflict implies two genuinely distinct, mutually
non-extending committed logs (a cryptographic split-view fork). -/
theorem same_size_root_conflict_implies_distinct_logs {Id Payload D : Type}
    (H : HashAlg D) (leafHash : Entry Id Payload → D)
    (log1 log2 : Log Id Payload)
    (hLen : log1.length = log2.length)
    (hRootNe : merkleHash H (log1.map leafHash) ≠ merkleHash H (log2.map leafHash)) :
    log1 ≠ log2 ∧ ¬ Extends log1 log2 ∧ ¬ Extends log2 log1 := by
  have hNe : log1 ≠ log2 := by
    intro hEq
    subst hEq
    exact hRootNe rfl
  refine ⟨hNe, ?_, ?_⟩
  · intro hExt
    exact hNe (extends_eq_of_length_eq hExt hLen.symm).symm
  · intro hExt
    exact hNe (extends_eq_of_length_eq hExt hLen)

private theorem hasConflict_of_mem_pair {D : Type} [BEq D] [LawfulBEq D] :
    ∀ {nodes : List (Checkpoint D)} {c1 c2 : Checkpoint D},
      c1 ∈ nodes → c2 ∈ nodes → c1.size = c2.size → c1.root ≠ c2.root →
      hasConflict nodes = true
  | [], _, _, h1, _, _, _ => by cases h1
  | x :: rest, c1, c2, h1, h2, hSz, hNe => by
      simp only [List.mem_cons] at h1 h2
      rcases h1 with rfl | h1Rest
      · rcases h2 with rfl | h2Rest
        · exact False.elim (hNe rfl)
        · unfold hasConflict
          simp only [Bool.or_eq_true]
          left
          refine List.any_eq_true.mpr ⟨c2, h2Rest, ?_⟩
          have hRt : (c2.root == c1.root) = false := by
            cases h : (c2.root == c1.root) with
            | false => rfl
            | true => exact False.elim (hNe (beq_iff_eq.mp h).symm)
          simp [hSz, hRt]
      · rcases h2 with rfl | h2Rest
        · unfold hasConflict
          simp only [Bool.or_eq_true]
          left
          refine List.any_eq_true.mpr ⟨c1, h1Rest, ?_⟩
          have hRt : (c1.root == c2.root) = false := by
            cases h : (c1.root == c2.root) with
            | false => rfl
            | true => exact False.elim (hNe (beq_iff_eq.mp h))
          simp [hSz, hRt]
        · unfold hasConflict
          simp only [Bool.or_eq_true]
          right
          exact hasConflict_of_mem_pair h1Rest h2Rest hSz hNe

/-- Split-view detection soundness: any timeline containing two checkpoints of
the same size with distinct Merkle roots is rejected by `auditGossipLinear`. -/
theorem conflict_rejects_gossip {D : Type} [BEq D] [LawfulBEq D]
    (H : HashAlg D) (proofs : List (ConsistencyHop D))
    (timeline : List (Checkpoint D))
    (c1 c2 : Checkpoint D)
    (h1 : c1 ∈ timeline) (h2 : c2 ∈ timeline)
    (hSz : c1.size = c2.size) (hNe : c1.root ≠ c2.root) :
    auditGossipLinear H proofs timeline = false := by
  have hConf : hasConflict (timeline ++ proofEndpoints proofs) = true :=
    hasConflict_of_mem_pair (List.mem_append_left _ h1) (List.mem_append_left _ h2) hSz hNe
  unfold auditGossipLinear
  simp [hConf]

/-- Proof-endpoint conflict soundness: any proof endpoint disagreeing with a
checkpoint in `timeline` at the same size is rejected by `auditGossipLinear`. -/
theorem proof_endpoint_conflict_rejects_gossip {D : Type} [BEq D] [LawfulBEq D]
    (H : HashAlg D) (proofs : List (ConsistencyHop D))
    (timeline : List (Checkpoint D))
    (c ep : Checkpoint D)
    (hC : c ∈ timeline) (hEp : ep ∈ proofEndpoints proofs)
    (hSz : c.size = ep.size) (hNe : c.root ≠ ep.root) :
    auditGossipLinear H proofs timeline = false := by
  have hConf : hasConflict (timeline ++ proofEndpoints proofs) = true :=
    hasConflict_of_mem_pair (List.mem_append_left _ hC) (List.mem_append_right _ hEp) hSz hNe
  unfold auditGossipLinear
  simp [hConf]

private theorem adjacent_extends_of_linked {Id Payload D : Type} [BEq D] [LawfulBEq D]
    (H : HashAlg D)
    (leafHash : Entry Id Payload → D)
    (hCF : CollisionFree H (fun d => ∃ e, leafHash e = d))
    (hLeafInj : ∀ {e1 e2}, leafHash e1 = leafHash e2 → e1 = e2)
    (proofs : List (ConsistencyHop D))
    (hValid : allProofsValid H proofs = true) :
    ∀ {cs : List (Checkpoint D)} {ls : List (Log Id Payload)},
      LogsMatchTimeline H leafHash cs ls →
      timelineLinked H proofs cs = true →
      ∀ (i : Nat) (hi1 : i + 1 < ls.length),
        Extends (ls[i]'(Nat.lt_of_succ_lt hi1)) (ls[i + 1]'hi1)
  | [], [], _, _, _, hi1 => False.elim (Nat.not_lt_zero _ hi1)
  | [_], [_], _, _, i, hi1 => by
      simp at hi1
  | c1 :: c2 :: cs, l1 :: l2 :: ls, ⟨hSz1, hRt1, hSz2, hRt2, hRest⟩, hLink, 0, _ => by
      unfold timelineLinked at hLink
      simp only [Bool.and_eq_true] at hLink
      rcases hLink with ⟨⟨_, hEdge⟩, _⟩
      unfold hasEdge at hEdge
      simp only [Bool.or_eq_true] at hEdge
      rcases hEdge with hEmpty | hProof
      · simp only [Bool.and_eq_true, beq_iff_eq] at hEmpty
        have hLen0 : l1.length = 0 := hSz1.symm.trans hEmpty.1
        have hNil : l1 = [] := List.eq_nil_of_length_eq_zero hLen0
        subst hNil
        exact ⟨l2, by simp⟩
      · rcases List.any_eq_true.mp hProof with ⟨p, hpMem, hpMatch⟩
        simp only [Bool.and_eq_true, beq_iff_eq] at hpMatch
        rcases hpMatch with ⟨⟨⟨hFromSz, hFromRt⟩, hToSz⟩, hToRt⟩
        have hpVer : verifyConsistencyBits H p.fromSize p.toSize p.fromRoot p.toRoot p.proof = true :=
          (List.all_eq_true.mp hValid) p hpMem
        rw [hFromSz, hFromRt, hToSz, hToRt, hSz1, hRt1, hSz2, hRt2] at hpVer
        exact verifyConsistencyBits_sound_extends H leafHash hCF hLeafInj l1 l2 p.proof hpVer
  | _ :: c2 :: cs, _ :: l2 :: ls, ⟨_, _, hRest⟩, hLink, i + 1, hi1 => by
      unfold timelineLinked at hLink
      simp only [Bool.and_eq_true] at hLink
      exact adjacent_extends_of_linked H leafHash hCF hLeafInj proofs hValid
        hRest hLink.2 i (Nat.lt_of_succ_lt_succ hi1)
  | [], _ :: _, h, _, _, _ => False.elim h
  | _ :: _, [], h, _, _, _ => False.elim h
  | [_], _ :: _ :: _, ⟨_, _, h⟩, _, _, _ => False.elim h
  | _ :: _ :: _, [_], ⟨_, _, h⟩, _, _, _ => False.elim h

private theorem extends_of_adjacent_chain {Id Payload : Type}
    (ls : List (Log Id Payload))
    (hAdj : ∀ (k : Nat) (hk : k + 1 < ls.length),
      Extends (ls[k]'(Nat.lt_of_succ_lt hk)) (ls[k + 1]'hk)) :
    ∀ (i j : Nat) (hij : i ≤ j) (hj : j < ls.length),
      Extends (ls[i]'(Nat.lt_of_le_of_lt hij hj)) (ls[j]'hj) := by
  intro i j hij hj
  induction j with
  | zero =>
      have hi0 : i = 0 := Nat.eq_zero_of_le_zero hij
      subst hi0
      exact extends_refl (ls[0]'hj)
  | succ k ih =>
      by_cases hEq : i = k + 1
      · subst hEq
        exact extends_refl (ls[k + 1]'hj)
      · have hik : i ≤ k := by omega
        have hk : k < ls.length := Nat.lt_of_succ_lt hj
        exact extends_trans (ih hik hk) (hAdj k hj)

/-- Gossip Linearity Theorem: if `auditGossipLinear` accepts a timeline and proof
set matching committed logs `logs`, then EVERY earlier checkpoint log is an
append-only prefix of EVERY later checkpoint log (`∀ i ≤ j, Extends logs[i] logs[j]`). -/
theorem timelineLinked_all_pairs_extend {Id Payload D : Type} [BEq D] [LawfulBEq D]
    (H : HashAlg D)
    (leafHash : Entry Id Payload → D)
    (hCF : CollisionFree H (fun d => ∃ e, leafHash e = d))
    (hLeafInj : ∀ {e1 e2}, leafHash e1 = leafHash e2 → e1 = e2)
    (proofs : List (ConsistencyHop D))
    (timeline : List (Checkpoint D))
    (logs : List (Log Id Payload))
    (hMatch : LogsMatchTimeline H leafHash timeline logs)
    (hAudit : auditGossipLinear H proofs timeline = true) :
    ∀ (i j : Nat) (hij : i ≤ j) (hj : j < logs.length),
      Extends (logs[i]'(Nat.lt_of_le_of_lt hij hj)) (logs[j]'hj) := by
  unfold auditGossipLinear at hAudit
  simp only [Bool.and_eq_true] at hAudit
  have hAdj := adjacent_extends_of_linked H leafHash hCF hLeafInj proofs hAudit.1.2 hMatch hAudit.2
  exact extends_of_adjacent_chain logs hAdj

/-- Gossip Retroactive Immutability Theorem: under `auditGossipLinear`, any
receipt verified via `verifyInclusionBits` against ANY checkpoint `logs[i]`
remains identically at the same index in EVERY later checkpoint `logs[j]`
(`i ≤ j`) and has a valid bit-level RFC 9162 inclusion proof against `logs[j]`. -/
theorem timelineLinked_preserves_all_receipts {Id D : Type} [BEq D] [LawfulBEq D]
    (H : HashAlg D)
    (leafHash : Entry Id ReceiptSpec → D)
    (hCF : CollisionFree H (fun d => ∃ e, leafHash e = d))
    (hLeafInj : ∀ {e1 e2}, leafHash e1 = leafHash e2 → e1 = e2)
    (proofs : List (ConsistencyHop D))
    (timeline : List (Checkpoint D))
    (logs : List (Log Id ReceiptSpec))
    (hMatch : LogsMatchTimeline H leafHash timeline logs)
    (hAudit : auditGossipLinear H proofs timeline = true)
    (i j : Nat) (hij : i ≤ j) (hj : j < logs.length)
    (entry : Entry Id ReceiptSpec) (idx : Nat) (incProof : List D)
    (hInc : verifyInclusionBits H (leafHash entry) idx
      (logs[i]'(Nat.lt_of_le_of_lt hij hj)).length
      (merkleHash H ((logs[i]'(Nat.lt_of_le_of_lt hij hj)).map leafHash)) incProof = true) :
    ∃ hIdxJ : idx < (logs[j]'hj).length,
      (logs[j]'hj)[idx]'hIdxJ = entry ∧
      verifyInclusionBits H (leafHash entry) idx (logs[j]'hj).length
        (merkleHash H ((logs[j]'hj).map leafHash))
        (inclusionPath H ((logs[j]'hj).map leafHash) idx) = true := by
  have hi : i < logs.length := Nat.lt_of_le_of_lt hij hj
  have hIdxI : idx < (logs[i]'hi).length := by
    unfold verifyInclusionBits at hInc
    by_cases hBad : (logs[i]'hi).length = 0 ∨ (logs[i]'hi).length ≤ idx
    · rcases hBad with h0 | hGe
      · simp [h0] at hInc
      · have hCond : ((logs[i]'hi).length == 0 || decide (idx ≥ (logs[i]'hi).length)) = true := by
          have : decide (idx ≥ (logs[i]'hi).length) = true := by simp [hGe]
          simp [this]
        rw [hCond] at hInc
        simp at hInc
    · omega
  have hIdxIMap : idx < ((logs[i]'hi).map leafHash).length := by simpa using hIdxI
  have hLeafEq : leafHash entry = ((logs[i]'hi).map leafHash)[idx]'hIdxIMap :=
    verifyInclusionBits_sound H (fun d => ∃ e, leafHash e = d) hCF
      ((logs[i]'hi).map leafHash) (leafHash entry) idx incProof hIdxIMap (by simpa using hInc)
  rw [List.getElem_map] at hLeafEq
  have hEntryI : entry = (logs[i]'hi)[idx]'hIdxI := hLeafInj hLeafEq
  have hExt : Extends (logs[i]'hi) (logs[j]'hj) :=
    timelineLinked_all_pairs_extend H leafHash hCF hLeafInj proofs timeline logs hMatch hAudit i j hij hj
  rcases hExt with ⟨suffix, hLogJEq⟩
  have hIdxJ : idx < (logs[j]'hj).length := by
    rw [hLogJEq, List.length_append]
    omega
  have hElemJ : (logs[j]'hj)[idx]'hIdxJ = entry := by
    have hAt : (logs[j]'hj)[idx]'hIdxJ = (logs[i]'hi)[idx]'hIdxI := by
      simp [hLogJEq, List.getElem_append_left hIdxI]
    rw [hAt, ← hEntryI]
  have hIdxJMap : idx < ((logs[j]'hj).map leafHash).length := by simpa using hIdxJ
  have hIncJ : verifyInclusionBits H (leafHash entry) idx (logs[j]'hj).length
      (merkleHash H ((logs[j]'hj).map leafHash))
      (inclusionPath H ((logs[j]'hj).map leafHash) idx) = true := by
    have hCom := verifyInclusionBits_complete H ((logs[j]'hj).map leafHash) idx hIdxJMap
    rw [List.getElem_map, hElemJ, List.length_map] at hCom
    exact hCom
  exact ⟨hIdxJ, hElemJ, hIncJ⟩

/-- Strictly ascending, adjacent-extending chain predicate over a list of logs. -/
def StrictExtendsChain {Id Payload : Type} : List (Log Id Payload) → Prop
  | [] => True
  | [_] => True
  | l1 :: l2 :: rest =>
      l1.length < l2.length ∧ Extends l1 l2 ∧ StrictExtendsChain (l2 :: rest)

/-- Canonical checkpoint list for a list of committed logs. -/
def checkpointsOf {Id Payload D : Type} (H : HashAlg D)
    (leafHash : Entry Id Payload → D) (logs : List (Log Id Payload)) : List (Checkpoint D) :=
  logs.map fun l => { size := l.length, root := merkleHash H (l.map leafHash) }

/-- Canonical adjacent RFC 9162 consistency proofs for a strictly growing chain
of logs (omitting the trivial proof when the earlier log is empty). -/
def adjacentProofsOf {Id Payload D : Type} (H : HashAlg D)
    (leafHash : Entry Id Payload → D) : List (Log Id Payload) → List (ConsistencyHop D)
  | [] => []
  | [_] => []
  | l1 :: l2 :: rest =>
      let tail := adjacentProofsOf H leafHash (l2 :: rest)
      if l1.length = 0 then
        tail
      else
        { fromSize := l1.length
          fromRoot := merkleHash H (l1.map leafHash)
          toSize := l2.length
          toRoot := merkleHash H (l2.map leafHash)
          proof := subproof H (l2.map leafHash) l1.length true } :: tail

private theorem strictExtends_first_lt_all {Id Payload : Type} :
    ∀ {l : Log Id Payload} {rest : List (Log Id Payload)},
      StrictExtendsChain (l :: rest) →
      ∀ l' ∈ rest, l.length < l'.length
  | _, [], _, _, hMem => by cases hMem
  | l1, l2 :: rest, ⟨hLt, _, hTail⟩, l', hMem => by
      simp only [List.mem_cons] at hMem
      rcases hMem with rfl | hInRest
      · exact hLt
      · exact Nat.lt_trans hLt (strictExtends_first_lt_all hTail l' hInRest)

private theorem allProofsValid_adjacentProofsOf {Id Payload D : Type} [BEq D] [LawfulBEq D]
    (H : HashAlg D) (leafHash : Entry Id Payload → D) :
    ∀ {logs : List (Log Id Payload)},
      StrictExtendsChain logs →
      allProofsValid H (adjacentProofsOf H leafHash logs) = true
  | [], _ => rfl
  | [_], _ => rfl
  | l1 :: l2 :: rest, ⟨hLt, hExt, hTail⟩ => by
      have hRest := allProofsValid_adjacentProofsOf H leafHash hTail
      unfold adjacentProofsOf
      by_cases h0 : l1.length = 0
      · simp [h0, hRest]
      · simp only [h0, ↓reduceIte, allProofsValid, List.all_cons, Bool.and_eq_true]
        refine ⟨?_, hRest⟩
        have hPos : 0 < l1.length := Nat.pos_of_ne_zero h0
        rcases hExt with ⟨suffix, hL2Eq⟩
        have hMapTake : (l2.map leafHash).take l1.length = l1.map leafHash := by
          rw [hL2Eq, List.map_append, List.take_left' (by simp)]
        have hCom := verifyConsistencyBits_complete H (l2.map leafHash) l1.length hPos (by simpa using hLt)
        rw [List.length_map, hMapTake] at hCom
        exact hCom

private theorem timelineLinked_subset {D : Type} [BEq D] (H : HashAlg D)
    {p1 p2 : List (ConsistencyHop D)} (hSub : ∀ p ∈ p1, p ∈ p2) :
    ∀ {cs : List (Checkpoint D)},
      timelineLinked H p1 cs = true → timelineLinked H p2 cs = true
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: rest, hLink => by
      unfold timelineLinked at hLink ⊢
      simp only [Bool.and_eq_true] at hLink ⊢
      refine ⟨⟨hLink.1.1, ?_⟩, timelineLinked_subset H hSub hLink.2⟩
      unfold hasEdge at hLink ⊢
      simp only [Bool.or_eq_true] at hLink ⊢
      rcases hLink.1.2 with hEmpty | hAny
      · exact Or.inl hEmpty
      · rcases List.any_eq_true.mp hAny with ⟨p, hpMem, hpEq⟩
        exact Or.inr (List.any_eq_true.mpr ⟨p, hSub p hpMem, hpEq⟩)

private theorem timelineLinked_checkpointsOf {Id Payload D : Type} [BEq D] [LawfulBEq D]
    (H : HashAlg D) (leafHash : Entry Id Payload → D) :
    ∀ {logs : List (Log Id Payload)},
      StrictExtendsChain logs →
      timelineLinked H (adjacentProofsOf H leafHash logs) (checkpointsOf H leafHash logs) = true
  | [], _ => rfl
  | [_], _ => rfl
  | l1 :: l2 :: rest, ⟨hLt, _, hTail⟩ => by
      have hRest := timelineLinked_checkpointsOf H leafHash hTail
      unfold checkpointsOf
      simp only [List.map_cons, timelineLinked, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨hLt, ?_⟩, ?_⟩
      · unfold hasEdge adjacentProofsOf
        by_cases h0 : l1.length = 0
        · simp only [h0, beq_self_eq_true, Bool.true_and, Bool.or_eq_true]
          left
          have hNil : l1 = [] := List.eq_nil_of_length_eq_zero h0
          subst hNil
          simp
        · simp only [h0, ↓reduceIte, Bool.or_eq_true]
          right
          exact List.any_eq_true.mpr ⟨_, List.mem_cons_self, by simp⟩
      · unfold adjacentProofsOf
        by_cases h0 : l1.length = 0
        · simpa [h0, checkpointsOf] using hRest
        · simp only [h0, ↓reduceIte]
          exact timelineLinked_subset H (fun p hp => List.mem_cons_of_mem _ hp)
            (by simpa [checkpointsOf] using hRest)

private theorem proofEndpoints_adjacentProofsOf_subset {Id Payload D : Type}
    (H : HashAlg D) (leafHash : Entry Id Payload → D) :
    ∀ (logs : List (Log Id Payload)) (ep : Checkpoint D),
      ep ∈ proofEndpoints (adjacentProofsOf H leafHash logs) →
      ep ∈ checkpointsOf H leafHash logs
  | [], _, hMem => by simp [adjacentProofsOf, proofEndpoints] at hMem
  | [_], _, hMem => by simp [adjacentProofsOf, proofEndpoints] at hMem
  | l1 :: l2 :: rest, ep, hMem => by
      unfold adjacentProofsOf at hMem
      by_cases h0 : l1.length = 0
      · simp only [h0, ↓reduceIte] at hMem
        have hTail := proofEndpoints_adjacentProofsOf_subset H leafHash (l2 :: rest) ep hMem
        exact List.mem_cons_of_mem _ hTail
      · simp only [h0, ↓reduceIte, proofEndpoints, List.flatMap_cons, List.mem_append,
          List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with (rfl | rfl) | hInTail
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · have hTail := proofEndpoints_adjacentProofsOf_subset H leafHash (l2 :: rest) ep hInTail
          exact List.mem_cons_of_mem _ hTail

private theorem hasConflict_of_all_mem_no_conflict {D : Type} [BEq D] [LawfulBEq D]
    {base : List (Checkpoint D)}
    (hNoPair : ∀ c1 ∈ base, ∀ c2 ∈ base, c1.size = c2.size → c1.root = c2.root) :
    ∀ {xs : List (Checkpoint D)},
      (∀ x ∈ xs, x ∈ base) →
      hasConflict xs = false
  | [], _ => rfl
  | x :: rest, hSub => by
      unfold hasConflict
      simp only [Bool.or_eq_false_iff]
      refine ⟨?_, hasConflict_of_all_mem_no_conflict hNoPair (fun y hy => hSub y (List.mem_cons_of_mem _ hy))⟩
      cases hAny : rest.any (fun d => d.size == x.size && !(d.root == x.root)) with
      | false => rfl
      | true =>
          rcases List.any_eq_true.mp hAny with ⟨d, hdMem, hdMatch⟩
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at hdMatch
          have hEq := hNoPair d (hSub d (List.mem_cons_of_mem _ hdMem)) x (hSub x List.mem_cons_self) hdMatch.1
          exact False.elim (hdMatch.2 hEq)

private theorem checkpointsOf_unique_size {Id Payload D : Type}
    (H : HashAlg D) (leafHash : Entry Id Payload → D) :
    ∀ {logs : List (Log Id Payload)},
      StrictExtendsChain logs →
      ∀ c1 ∈ checkpointsOf H leafHash logs,
      ∀ c2 ∈ checkpointsOf H leafHash logs,
      c1.size = c2.size → c1.root = c2.root
  | [], _, _, h1, _, _, _ => by cases h1
  | l :: rest, hChain, c1, h1, c2, h2, hSz => by
      simp only [checkpointsOf, List.map_cons, List.mem_cons] at h1 h2
      rcases h1 with rfl | h1Rest
      · rcases h2 with rfl | h2Rest
        · rfl
        · rcases List.mem_map.mp h2Rest with ⟨l', hl'Mem, rfl⟩
          have hLt := strictExtends_first_lt_all hChain l' hl'Mem
          dsimp only at hSz
          omega
      · rcases h2 with rfl | h2Rest
        · rcases List.mem_map.mp h1Rest with ⟨l', hl'Mem, rfl⟩
          have hLt := strictExtends_first_lt_all hChain l' hl'Mem
          dsimp only at hSz
          omega
        · cases rest with
          | nil => cases h1Rest
          | cons l2 ls =>
              exact checkpointsOf_unique_size H leafHash hChain.2.2 c1 h1Rest c2 h2Rest hSz

/-- Gossip completeness: any strictly growing chain of committed logs with its
canonical checkpoints and exported RFC 9162 `subproof`s is accepted by
`auditGossipLinear`. -/
theorem auditGossipLinear_complete {Id Payload D : Type} [BEq D] [LawfulBEq D]
    (H : HashAlg D) (leafHash : Entry Id Payload → D)
    (logs : List (Log Id Payload))
    (hChain : StrictExtendsChain logs) :
    auditGossipLinear H (adjacentProofsOf H leafHash logs)
      (checkpointsOf H leafHash logs) = true := by
  have hSubEp : ∀ ep ∈ proofEndpoints (adjacentProofsOf H leafHash logs),
      ep ∈ checkpointsOf H leafHash logs :=
    proofEndpoints_adjacentProofsOf_subset H leafHash logs
  have hNoConf : hasConflict (checkpointsOf H leafHash logs ++ proofEndpoints (adjacentProofsOf H leafHash logs)) = false := by
    refine hasConflict_of_all_mem_no_conflict (checkpointsOf_unique_size H leafHash hChain) ?_
    intro x hx
    rcases List.mem_append.mp hx with hIn | hEp
    · exact hIn
    · exact hSubEp x hEp
  have hCov : (proofEndpoints (adjacentProofsOf H leafHash logs)).all (fun ep =>
      (checkpointsOf H leafHash logs).any (fun c => c.size == ep.size && c.root == ep.root)) = true := by
    refine List.all_eq_true.mpr ?_
    intro ep hEp
    exact List.any_eq_true.mpr ⟨ep, hSubEp ep hEp, by simp⟩
  unfold auditGossipLinear
  simp only [Bool.and_eq_true, Bool.not_eq_true']
  exact ⟨⟨⟨hNoConf, hCov⟩,
    allProofsValid_adjacentProofsOf H leafHash hChain⟩,
    timelineLinked_checkpointsOf H leafHash hChain⟩

private theorem list_map_inj_gossip {α β : Type} {f : α → β}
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

/-- Fork impossibility: under collision freedom and injective leaf hashing, two
distinct equal-length logs cannot both appear in any timeline accepted by
`auditGossipLinear`. -/
theorem fork_cannot_share_linked_timeline {Id Payload D : Type} [BEq D] [LawfulBEq D]
    (H : HashAlg D)
    (leafHash : Entry Id Payload → D)
    (hCF : CollisionFree H (fun d => ∃ e, leafHash e = d))
    (hLeafInj : ∀ {e1 e2}, leafHash e1 = leafHash e2 → e1 = e2)
    (proofs : List (ConsistencyHop D))
    (timeline : List (Checkpoint D))
    (log1 log2 : Log Id Payload)
    (hLen : log1.length = log2.length)
    (hNe : log1 ≠ log2)
    (h1 : Checkpoint.mk log1.length (merkleHash H (log1.map leafHash)) ∈ timeline)
    (h2 : Checkpoint.mk log2.length (merkleHash H (log2.map leafHash)) ∈ timeline) :
    auditGossipLinear H proofs timeline = false := by
  have hRootNe : merkleHash H (log1.map leafHash) ≠ merkleHash H (log2.map leafHash) := by
    intro hEq
    have hMapEq : log1.map leafHash = log2.map leafHash :=
      merkleHash_injective H (fun d => ∃ e, leafHash e = d) hCF
        (log1.map leafHash) (log2.map leafHash)
        (by intro d hd; rcases List.mem_map.mp hd with ⟨e, _, rfl⟩; exact ⟨e, rfl⟩)
        (by intro d hd; rcases List.mem_map.mp hd with ⟨e, _, rfl⟩; exact ⟨e, rfl⟩)
        hEq
    exact hNe (list_map_inj_gossip hLeafInj hMapEq)
  exact conflict_rejects_gossip H proofs timeline _ _ h1 h2 hLen hRootNe

end Merci.Ledger.Gossip
