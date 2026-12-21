import Merci.Ledger.Protocol

/-!
# RFC 9162 Merkle history trees, inclusion/consistency proofs, and splicing

Formal model of the SHA-256 RFC 9162 Section 2 history-tree profile used by
`merci::ledger` via `titania::tree`:
- largest power of two strictly below `n` (`splitPoint`),
- Merkle tree hash (`merkleHash`) and full-tree binding injectivity under
  domain-separated collision resistance (`merkleHash_injective`),
- minimal inclusion paths (`inclusionPath`), structural verification
  (`evalInclusion`), completeness (`inclusion_complete`), and collision-free
  soundness (`inclusion_sound`),
- minimal consistency subproofs (`subproof`), structural verification
  (`evalConsistency`), completeness (`consistency_complete`), collision-free
  prefix soundness (`consistency_sound_prefix`), and power-of-two splicing
  (`consistency_splice_pow2`, matching `titania::tree::try_splice`),
- direct bridge (`ledger_consistency_implies_extends`) to
  `Merci.Ledger.Protocol.Extends`,
- executable RFC 9162 bit-level verifiers (`verifyInclusionBits` and
  `verifyConsistencyBits`) matching `titania::tree`, proved equivalent inside
  Lean 4 core (`verifyInclusionBits_iff_evalInclusion`, and
  `verifyConsistencyBits_iff_evalConsistency` under strict growth `m < n`)
  with direct bit-level completeness, soundness, and `Protocol.Extends`
  corollaries.

Every theorem is proved purely in Lean 4 core with zero external dependencies
and zero extra axioms.
-/

namespace Merci.Ledger.Merkle

/-- Abstract RFC 9162 hash algebra over digest type `D`: empty tree root and
interior node combiner. -/
structure HashAlg (D : Type) where
  empty : D
  node : D → D → D

/-- Collision resistance and RFC 9162 domain separation (`0x00` leaf vs `0x01`
interior node, distinct from the empty-tree digest). -/
structure CollisionFree {D : Type} (H : HashAlg D) (isLeaf : D → Prop) : Prop where
  node_inj : ∀ {a b c d}, H.node a b = H.node c d → a = c ∧ b = d
  leaf_ne_node : ∀ {x l r}, isLeaf x → x ≠ H.node l r
  empty_ne_leaf : ∀ {x}, isLeaf x → H.empty ≠ x
  empty_ne_node : ∀ {l r}, H.empty ≠ H.node l r

/-- Exact power-of-two predicate (`p = 2 ^ k`). -/
def IsPow2 (p : Nat) : Prop :=
  ∃ k : Nat, p = 2 ^ k

/-- Helper doubling `acc` while `2 * acc < n` to find the largest power of two
strictly less than `n`. -/
def splitPointAux (n acc : Nat) : Nat :=
  if h : 2 * acc < n ∧ 0 < acc then
    splitPointAux n (2 * acc)
  else
    acc
termination_by n - acc
decreasing_by omega

/-- Largest power of two strictly less than `n` (returns `0` when `n ≤ 1`). -/
def splitPoint (n : Nat) : Nat :=
  if n ≤ 1 then 0 else splitPointAux n 1

private theorem isPow2_one : IsPow2 1 := ⟨0, rfl⟩

private theorem isPow2_double {p : Nat} (h : IsPow2 p) : IsPow2 (2 * p) := by
  rcases h with ⟨k, rfl⟩
  refine ⟨k + 1, ?_⟩
  rw [Nat.pow_succ, Nat.mul_comm]

private theorem pow2_pos (k : Nat) : 0 < 2 ^ k :=
  Nat.two_pow_pos k

private theorem splitPointAux_spec (n acc : Nat)
    (hPos : 0 < acc) (hLt : acc < n) (hPow : IsPow2 acc) :
    0 < splitPointAux n acc ∧
      splitPointAux n acc < n ∧
      n ≤ 2 * splitPointAux n acc ∧
      IsPow2 (splitPointAux n acc) := by
  unfold splitPointAux
  split
  · next h =>
      exact splitPointAux_spec n (2 * acc) (by omega) h.1 (isPow2_double hPow)
  · next h =>
      have hGe : n ≤ 2 * acc := by omega
      exact ⟨hPos, hLt, hGe, hPow⟩
termination_by n - acc
decreasing_by omega

/-- For `n ≥ 2`, `splitPoint n` is a power of two satisfying
`0 < splitPoint n < n ≤ 2 * splitPoint n`. -/
theorem splitPoint_spec {n : Nat} (hn : 2 ≤ n) :
    0 < splitPoint n ∧
      splitPoint n < n ∧
      n ≤ 2 * splitPoint n ∧
      IsPow2 (splitPoint n) := by
  have hNotLe : ¬ (n ≤ 1) := by omega
  simp only [splitPoint, hNotLe, ↓reduceIte]
  exact splitPointAux_spec n 1 (by omega) (by omega) isPow2_one

theorem splitPoint_pos {n : Nat} (hn : 2 ≤ n) : 0 < splitPoint n :=
  (splitPoint_spec hn).1

theorem splitPoint_lt {n : Nat} (hn : 2 ≤ n) : splitPoint n < n :=
  (splitPoint_spec hn).2.1

theorem splitPoint_ge_half {n : Nat} (hn : 2 ≤ n) : n ≤ 2 * splitPoint n :=
  (splitPoint_spec hn).2.2.1

theorem splitPoint_isPow2 {n : Nat} (hn : 2 ≤ n) : IsPow2 (splitPoint n) :=
  (splitPoint_spec hn).2.2.2

/-- Maximality: any power of two strictly below `n` is at most `splitPoint n`. -/
theorem splitPoint_maximal {n p : Nat} (hn : 2 ≤ n) (hPow : IsPow2 p) (hLt : p < n) :
    p ≤ splitPoint n := by
  obtain ⟨_, _, hGe, hSPow⟩ := splitPoint_spec hn
  rcases hPow with ⟨a, rfl⟩
  rcases hSPow with ⟨b, hEq⟩
  rw [hEq] at hGe ⊢
  by_cases hLe : a ≤ b
  · exact Nat.pow_le_pow_right (by omega) hLe
  · have hStep : b + 1 ≤ a := by omega
    have hPowLe : 2 ^ (b + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) hStep
    have hMul : 2 * 2 ^ b = 2 ^ (b + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    omega

/-- Unique characterization of `splitPoint n`: `k = splitPoint n` iff `k` is a
power of two with `k < n ≤ 2 * k`. -/
theorem splitPoint_eq_of_bounds {n k : Nat}
    (hPow : IsPow2 k) (hLt : k < n) (hGe : n ≤ 2 * k) :
    splitPoint n = k := by
  rcases hPow with ⟨a, rfl⟩
  have hPos : 0 < 2 ^ a := pow2_pos a
  have hn : 2 ≤ n := by omega
  have hLe1 : 2 ^ a ≤ splitPoint n := splitPoint_maximal hn ⟨a, rfl⟩ hLt
  obtain ⟨_, hSLt, _, hSPow⟩ := splitPoint_spec hn
  rcases hSPow with ⟨b, hEq⟩
  rw [hEq] at hLe1 hSLt ⊢
  by_cases hLe : b ≤ a
  · have hLe2 : 2 ^ b ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) hLe
    omega
  · have hStep : a + 1 ≤ b := by omega
    have hPowLe : 2 ^ (a + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hStep
    have hMul : 2 * 2 ^ a = 2 ^ (a + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    omega

/-- RFC 9162 Merkle tree hash (`MTH`) over prehashed leaves `xs`. -/
def merkleHash {D : Type} (H : HashAlg D) (xs : List D) : D :=
  if h0 : xs.length = 0 then
    H.empty
  else if h1 : xs.length = 1 then
    xs[0]'(by omega)
  else
    let k := splitPoint xs.length
    H.node (merkleHash H (xs.take k)) (merkleHash H (xs.drop k))
termination_by xs.length
decreasing_by
  · have := splitPoint_lt (n := xs.length) (by omega)
    simp [List.length_take]; omega
  · have := splitPoint_pos (n := xs.length) (by omega)
    simp [List.length_drop]; omega

@[simp]
theorem merkleHash_nil {D : Type} (H : HashAlg D) :
    merkleHash H [] = H.empty := by
  unfold merkleHash
  simp

@[simp]
theorem merkleHash_singleton {D : Type} (H : HashAlg D) (x : D) :
    merkleHash H [x] = x := by
  unfold merkleHash
  simp

theorem merkleHash_split {D : Type} (H : HashAlg D) {xs : List D} (h : 2 ≤ xs.length) :
    merkleHash H xs =
      H.node (merkleHash H (xs.take (splitPoint xs.length)))
        (merkleHash H (xs.drop (splitPoint xs.length))) := by
  conv => lhs; unfold merkleHash
  have h0 : xs.length ≠ 0 := by omega
  have h1 : xs.length ≠ 1 := by omega
  simp [h0, h1]

private theorem mem_take_of_mem {α : Type} {xs : List α} {k : Nat} {x : α}
    (h : x ∈ xs.take k) : x ∈ xs := by
  have hEq := List.take_append_drop k xs
  rw [← hEq]
  exact List.mem_append_left _ h

private theorem mem_drop_of_mem {α : Type} {xs : List α} {k : Nat} {x : α}
    (h : x ∈ xs.drop k) : x ∈ xs := by
  have hEq := List.take_append_drop k xs
  rw [← hEq]
  exact List.mem_append_right _ h

/-- Full-tree binding: under collision resistance and leaf/node/empty domain
separation, equal Merkle roots force identical leaf sequences regardless of
claimed tree length. -/
theorem merkleHash_injective {D : Type} (H : HashAlg D) (isLeaf : D → Prop)
    (hCF : CollisionFree H isLeaf)
    (xs ys : List D)
    (hXs : ∀ x ∈ xs, isLeaf x)
    (hYs : ∀ y ∈ ys, isLeaf y)
    (hEq : merkleHash H xs = merkleHash H ys) :
    xs = ys := by
  match xs, ys with
  | [], [] => rfl
  | [], [y] =>
      simp only [merkleHash_nil, merkleHash_singleton] at hEq
      exact absurd hEq (hCF.empty_ne_leaf (hYs y (by simp)))
  | [], y1 :: y2 :: yrest =>
      have hyLen : 2 ≤ (y1 :: y2 :: yrest).length := by simp
      rw [merkleHash_nil, merkleHash_split H hyLen] at hEq
      exact absurd hEq hCF.empty_ne_node
  | [x], [] =>
      simp only [merkleHash_singleton, merkleHash_nil] at hEq
      exact absurd hEq.symm (hCF.empty_ne_leaf (hXs x (by simp)))
  | [x], [y] =>
      simp only [merkleHash_singleton] at hEq
      rw [hEq]
  | [x], y1 :: y2 :: yrest =>
      have hyLen : 2 ≤ (y1 :: y2 :: yrest).length := by simp
      rw [merkleHash_singleton, merkleHash_split H hyLen] at hEq
      exact absurd hEq (hCF.leaf_ne_node (hXs x (by simp)))
  | x1 :: x2 :: xrest, [] =>
      have hxLen : 2 ≤ (x1 :: x2 :: xrest).length := by simp
      rw [merkleHash_split H hxLen, merkleHash_nil] at hEq
      exact absurd hEq.symm hCF.empty_ne_node
  | x1 :: x2 :: xrest, [y] =>
      have hxLen : 2 ≤ (x1 :: x2 :: xrest).length := by simp
      rw [merkleHash_split H hxLen, merkleHash_singleton] at hEq
      exact absurd hEq.symm (hCF.leaf_ne_node (hYs y (by simp)))
  | x1 :: x2 :: xrest, y1 :: y2 :: yrest =>
      have hxLen : 2 ≤ (x1 :: x2 :: xrest).length := by simp
      have hyLen : 2 ≤ (y1 :: y2 :: yrest).length := by simp
      rw [merkleHash_split H hxLen, merkleHash_split H hyLen] at hEq
      obtain ⟨hLeft, hRight⟩ := hCF.node_inj hEq
      have hTakeEq :
          (x1 :: x2 :: xrest).take (splitPoint (x1 :: x2 :: xrest).length) =
          (y1 :: y2 :: yrest).take (splitPoint (y1 :: y2 :: yrest).length) :=
        merkleHash_injective H isLeaf hCF
          ((x1 :: x2 :: xrest).take (splitPoint (x1 :: x2 :: xrest).length))
          ((y1 :: y2 :: yrest).take (splitPoint (y1 :: y2 :: yrest).length))
          (fun x hx => hXs x (mem_take_of_mem hx))
          (fun y hy => hYs y (mem_take_of_mem hy))
          hLeft
      have hDropEq :
          (x1 :: x2 :: xrest).drop (splitPoint (x1 :: x2 :: xrest).length) =
          (y1 :: y2 :: yrest).drop (splitPoint (y1 :: y2 :: yrest).length) :=
        merkleHash_injective H isLeaf hCF
          ((x1 :: x2 :: xrest).drop (splitPoint (x1 :: x2 :: xrest).length))
          ((y1 :: y2 :: yrest).drop (splitPoint (y1 :: y2 :: yrest).length))
          (fun x hx => hXs x (mem_drop_of_mem hx))
          (fun y hy => hYs y (mem_drop_of_mem hy))
          hRight
      calc
        x1 :: x2 :: xrest =
            (x1 :: x2 :: xrest).take (splitPoint (x1 :: x2 :: xrest).length) ++
              (x1 :: x2 :: xrest).drop (splitPoint (x1 :: x2 :: xrest).length) :=
          (List.take_append_drop _ _).symm
        _ = (y1 :: y2 :: yrest).take (splitPoint (y1 :: y2 :: yrest).length) ++
              (y1 :: y2 :: yrest).drop (splitPoint (y1 :: y2 :: yrest).length) := by
          rw [hTakeEq, hDropEq]
        _ = y1 :: y2 :: yrest := List.take_append_drop _ _
termination_by xs.length + ys.length
decreasing_by
  · have hx := splitPoint_lt (n := (x1 :: x2 :: xrest).length) (by simp)
    have hy := splitPoint_lt (n := (y1 :: y2 :: yrest).length) (by simp)
    simp only [List.length_take, List.length_cons] at hx hy ⊢
    omega
  · have hx := splitPoint_pos (n := (x1 :: x2 :: xrest).length) (by simp)
    have hy := splitPoint_pos (n := (y1 :: y2 :: yrest).length) (by simp)
    simp only [List.length_drop, List.length_cons] at hx hy ⊢
    omega

/-- Minimal RFC 9162 inclusion proof path (leaf-to-root sibling order),
matching `titania::tree::inclusion_path`. -/
def inclusionPath {D : Type} (H : HashAlg D) (xs : List D) (idx : Nat) : List D :=
  if xs.length ≤ 1 then
    []
  else
    let k := splitPoint xs.length
    if idx < k then
      inclusionPath H (xs.take k) idx ++ [merkleHash H (xs.drop k)]
    else
      inclusionPath H (xs.drop k) (idx - k) ++ [merkleHash H (xs.take k)]
termination_by xs.length
decreasing_by
  · have := splitPoint_lt (n := xs.length) (by omega)
    simp [List.length_take]; omega
  · have := splitPoint_pos (n := xs.length) (by omega)
    simp [List.length_drop]; omega

/-- Structural top-down inclusion evaluator over a reversed (root-to-leaf)
inclusion proof. -/
def evalInclusionRev {D : Type} (H : HashAlg D) (leaf : D) (idx size : Nat)
    (revProof : List D) : Option D :=
  if size = 0 then
    none
  else if size = 1 then
    if idx = 0 ∧ revProof.isEmpty then some leaf else none
  else
    match revProof with
    | [] => none
    | sib :: rest =>
      let k := splitPoint size
      if idx < k then
        (evalInclusionRev H leaf idx k rest).map fun left => H.node left sib
      else
        (evalInclusionRev H leaf (idx - k) (size - k) rest).map fun right => H.node sib right
termination_by size
decreasing_by
  · exact splitPoint_lt (n := size) (by omega)
  · have := splitPoint_pos (n := size) (by omega); omega

/-- Structural inclusion proof evaluator in RFC leaf-to-root order. -/
def evalInclusion {D : Type} (H : HashAlg D) (leaf : D) (idx size : Nat)
    (proof : List D) : Option D :=
  evalInclusionRev H leaf idx size proof.reverse

private theorem evalInclusionRev_complete {D : Type} (H : HashAlg D)
    (xs : List D) (idx : Nat) (hIdx : idx < xs.length) :
    evalInclusionRev H (xs[idx]'hIdx) idx xs.length (inclusionPath H xs idx).reverse =
      some (merkleHash H xs) := by
  by_cases h1 : xs.length = 1
  · have hIdx0 : idx = 0 := by omega
    have hPath : inclusionPath H xs idx = [] := by
      unfold inclusionPath
      simp [h1]
    have hHash : merkleHash H xs = xs[0]'(by omega) := by
      unfold merkleHash
      simp [h1]
    rw [hPath, hHash]
    unfold evalInclusionRev
    simp [h1, hIdx0]
  · have hGe2 : 2 ≤ xs.length := by omega
    have h0 : xs.length ≠ 0 := by omega
    have hNotLe1 : ¬ (xs.length ≤ 1) := by omega
    have hkPos : 0 < splitPoint xs.length := splitPoint_pos hGe2
    have hkLt : splitPoint xs.length < xs.length := splitPoint_lt hGe2
    have hPath : inclusionPath H xs idx =
        if idx < splitPoint xs.length then
          inclusionPath H (xs.take (splitPoint xs.length)) idx ++
            [merkleHash H (xs.drop (splitPoint xs.length))]
        else
          inclusionPath H (xs.drop (splitPoint xs.length)) (idx - splitPoint xs.length) ++
            [merkleHash H (xs.take (splitPoint xs.length))] := by
      conv => lhs; unfold inclusionPath
      simp [hNotLe1]
    rw [merkleHash_split H hGe2, hPath]
    split
    · next hLeft =>
        rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
        conv => lhs; unfold evalInclusionRev
        simp only [h0, h1, ↓reduceIte, hLeft]
        have hLenTake : (xs.take (splitPoint xs.length)).length = splitPoint xs.length := by
          simp [List.length_take]; omega
        have hIdxTake : idx < (xs.take (splitPoint xs.length)).length := by omega
        have hElem : (xs.take (splitPoint xs.length))[idx]'hIdxTake = xs[idx]'hIdx :=
          List.getElem_take
        have ih := evalInclusionRev_complete H (xs.take (splitPoint xs.length)) idx hIdxTake
        rw [hElem, hLenTake] at ih
        rw [ih]
        rfl
    · next hRight =>
        rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
        conv => lhs; unfold evalInclusionRev
        simp only [h0, h1, ↓reduceIte, hRight]
        have hLenDrop : (xs.drop (splitPoint xs.length)).length = xs.length - splitPoint xs.length :=
          List.length_drop
        have hIdxDrop : idx - splitPoint xs.length < (xs.drop (splitPoint xs.length)).length := by
          omega
        have hElem :
            (xs.drop (splitPoint xs.length))[idx - splitPoint xs.length]'hIdxDrop = xs[idx]'hIdx := by
          rw [List.getElem_drop]
          congr 1
          omega
        have ih := evalInclusionRev_complete H (xs.drop (splitPoint xs.length))
          (idx - splitPoint xs.length) hIdxDrop
        rw [hElem, hLenDrop] at ih
        rw [ih]
        rfl
termination_by xs.length
decreasing_by
  · have := splitPoint_lt (n := xs.length) hGe2
    omega
  · have := splitPoint_pos (n := xs.length) hGe2
    omega

/-- Inclusion completeness: every generated `inclusionPath` reconstructs the
exact `merkleHash`. -/
theorem inclusion_complete {D : Type} (H : HashAlg D)
    (xs : List D) (idx : Nat) (hIdx : idx < xs.length) :
    evalInclusion H (xs[idx]'hIdx) idx xs.length (inclusionPath H xs idx) =
      some (merkleHash H xs) :=
  evalInclusionRev_complete H xs idx hIdx

private theorem evalInclusionRev_sound {D : Type} (H : HashAlg D) (isLeaf : D → Prop)
    (hCF : CollisionFree H isLeaf)
    (xs : List D) (leaf : D) (idx : Nat) (revProof : List D)
    (hIdx : idx < xs.length)
    (hEval : evalInclusionRev H leaf idx xs.length revProof = some (merkleHash H xs)) :
    leaf = xs[idx]'hIdx := by
  by_cases h1 : xs.length = 1
  · have hIdx0 : idx = 0 := by omega
    have hHash : merkleHash H xs = xs[0]'(by omega) := by
      unfold merkleHash
      simp [h1]
    unfold evalInclusionRev at hEval
    rw [hHash] at hEval
    simp [h1, hIdx0] at hEval
    subst hIdx0
    exact hEval.2
  · have hGe2 : 2 ≤ xs.length := by omega
    have h0 : xs.length ≠ 0 := by omega
    have hkPos : 0 < splitPoint xs.length := splitPoint_pos hGe2
    have hkLt : splitPoint xs.length < xs.length := splitPoint_lt hGe2
    rw [merkleHash_split H hGe2] at hEval
    unfold evalInclusionRev at hEval
    simp only [h0, h1, ↓reduceIte] at hEval
    cases revProof with
    | nil => cases hEval
    | cons sib rest =>
        simp only at hEval
        by_cases hLeft : idx < splitPoint xs.length
        · simp only [hLeft, ↓reduceIte, Option.map_eq_some_iff] at hEval
          rcases hEval with ⟨leftVal, hSub, hNodeEq⟩
          obtain ⟨hLeftEq, _⟩ := hCF.node_inj hNodeEq
          have hLenTake : (xs.take (splitPoint xs.length)).length = splitPoint xs.length := by
            simp [List.length_take]; omega
          have hIdxTake : idx < (xs.take (splitPoint xs.length)).length := by omega
          rw [← hLenTake, hLeftEq] at hSub
          have ih := evalInclusionRev_sound H isLeaf hCF
            (xs.take (splitPoint xs.length)) leaf idx rest hIdxTake hSub
          rw [List.getElem_take] at ih
          exact ih
        · simp only [hLeft, ↓reduceIte, Option.map_eq_some_iff] at hEval
          rcases hEval with ⟨rightVal, hSub, hNodeEq⟩
          obtain ⟨_, hRightEq⟩ := hCF.node_inj hNodeEq
          have hLenDrop : (xs.drop (splitPoint xs.length)).length = xs.length - splitPoint xs.length :=
            List.length_drop
          have hIdxDrop : idx - splitPoint xs.length < (xs.drop (splitPoint xs.length)).length := by
            omega
          rw [← hLenDrop, hRightEq] at hSub
          have ih := evalInclusionRev_sound H isLeaf hCF
            (xs.drop (splitPoint xs.length)) leaf (idx - splitPoint xs.length) rest hIdxDrop hSub
          rw [List.getElem_drop] at ih
          have hIdxEq : splitPoint xs.length + (idx - splitPoint xs.length) = idx := by omega
          simpa [hIdxEq] using ih
termination_by xs.length
decreasing_by
  · have := splitPoint_lt (n := xs.length) hGe2
    simp [List.length_take]; omega
  · have := splitPoint_pos (n := xs.length) hGe2
    simp [List.length_drop]; omega

/-- Inclusion soundness: under collision resistance, any inclusion proof
evaluating to `merkleHash H xs` at `idx` proves `leaf = xs[idx]`. -/
theorem inclusion_sound {D : Type} (H : HashAlg D) (isLeaf : D → Prop)
    (hCF : CollisionFree H isLeaf)
    (xs : List D) (leaf : D) (idx : Nat) (proof : List D)
    (hIdx : idx < xs.length)
    (hEval : evalInclusion H leaf idx xs.length proof = some (merkleHash H xs)) :
    leaf = xs[idx]'hIdx :=
  evalInclusionRev_sound H isLeaf hCF xs leaf idx proof.reverse hIdx hEval

/-- Minimal RFC 9162 consistency subproof, matching `titania::tree::subproof`. -/
def subproof {D : Type} (H : HashAlg D) (xs : List D) (m : Nat) (whole : Bool) : List D :=
  if m = xs.length then
    if whole then [] else [merkleHash H xs]
  else if xs.length ≤ 1 then
    []
  else
    let k := splitPoint xs.length
    if m ≤ k then
      subproof H (xs.take k) m whole ++ [merkleHash H (xs.drop k)]
    else
      subproof H (xs.drop k) (m - k) false ++ [merkleHash H (xs.take k)]
termination_by xs.length
decreasing_by
  · have := splitPoint_lt (n := xs.length) (by omega)
    simp [List.length_take]; omega
  · have := splitPoint_pos (n := xs.length) (by omega)
    simp [List.length_drop]; omega

/-- Structural top-down consistency evaluator over a reversed consistency proof,
reconstructing `(earlierRoot, laterRoot)`. -/
def evalConsistencyRev {D : Type} (H : HashAlg D) (m n : Nat) (seed : D) (whole : Bool)
    (revProof : List D) : Option (D × D) :=
  if m = n then
    if m = 0 then
      none
    else if whole then
      if revProof.isEmpty then some (seed, seed) else none
    else
      match revProof with
      | [sub] => some (sub, sub)
      | _ => none
  else if n ≤ 1 ∨ m = 0 ∨ n < m then
    none
  else
    match revProof with
    | [] => none
    | sib :: rest =>
      let k := splitPoint n
      if m ≤ k then
        (evalConsistencyRev H m k seed whole rest).map fun p => (p.1, H.node p.2 sib)
      else
        (evalConsistencyRev H (m - k) (n - k) seed false rest).map fun p =>
          (H.node sib p.1, H.node sib p.2)
termination_by n
decreasing_by
  · exact splitPoint_lt (n := n) (by omega)
  · have := splitPoint_pos (n := n) (by omega); omega

/-- Structural consistency evaluator in RFC order. -/
def evalConsistency {D : Type} (H : HashAlg D) (m n : Nat) (earlierRoot : D)
    (proof : List D) : Option (D × D) :=
  evalConsistencyRev H m n earlierRoot true proof.reverse

private theorem list_take_take_le {α : Type} (xs : List α) {m k : Nat} (h : m ≤ k) :
    (xs.take k).take m = xs.take m := by
  rw [List.take_take]
  simp [Nat.min_eq_left h]

private theorem list_take_drop_eq {α : Type} (xs : List α) {k m : Nat} :
    (xs.take m).drop k = (xs.drop k).take (m - k) := by
  induction xs generalizing k m with
  | nil => simp
  | cons a rest ih =>
      cases k with
      | zero => simp
      | succ k' =>
          cases m with
          | zero => simp
          | succ m' =>
              simp only [List.take_succ_cons, List.drop_succ_cons, Nat.succ_sub_succ_eq_sub]
              exact ih

private theorem splitPoint_prefix_eq {m n : Nat}
    (hGe2 : 2 ≤ n) (hGt : splitPoint n < m) (hLe : m ≤ n) :
    splitPoint m = splitPoint n := by
  have hPow := splitPoint_isPow2 hGe2
  have hHalf := splitPoint_ge_half hGe2
  exact splitPoint_eq_of_bounds hPow hGt (by omega)

private theorem evalConsistencyRev_complete {D : Type} (H : HashAlg D)
    (xs : List D) (m : Nat) (whole : Bool) (seed : D)
    (hmPos : 0 < m) (hmLe : m ≤ xs.length)
    (hSeed : whole = true → seed = merkleHash H (xs.take m)) :
    evalConsistencyRev H m xs.length seed whole (subproof H xs m whole).reverse =
      some (merkleHash H (xs.take m), merkleHash H xs) := by
  by_cases hEq : m = xs.length
  · subst hEq
    have hTakeAll : xs.take xs.length = xs := List.take_length
    have hSub : subproof H xs xs.length whole = if whole then [] else [merkleHash H xs] := by
      unfold subproof
      simp
    rw [hSub]
    cases whole with
    | true =>
        have hSeedEq : seed = merkleHash H xs := by
          have := hSeed rfl
          simpa [hTakeAll] using this
        unfold evalConsistencyRev
        have hNe0 : xs.length ≠ 0 := by omega
        simp [hNe0, hTakeAll, hSeedEq]
    | false =>
        unfold evalConsistencyRev
        have hNe0 : xs.length ≠ 0 := by omega
        simp [hNe0, hTakeAll]
  · have hGe2 : 2 ≤ xs.length := by omega
    have hNotLe1 : ¬ (xs.length ≤ 1) := by omega
    have hNotBad : ¬ (xs.length ≤ 1 ∨ m = 0 ∨ xs.length < m) := by omega
    have hkPos : 0 < splitPoint xs.length := splitPoint_pos hGe2
    have hkLt : splitPoint xs.length < xs.length := splitPoint_lt hGe2
    have hSub : subproof H xs m whole =
        if m ≤ splitPoint xs.length then
          subproof H (xs.take (splitPoint xs.length)) m whole ++
            [merkleHash H (xs.drop (splitPoint xs.length))]
        else
          subproof H (xs.drop (splitPoint xs.length)) (m - splitPoint xs.length) false ++
            [merkleHash H (xs.take (splitPoint xs.length))] := by
      conv => lhs; unfold subproof
      simp [hEq, hNotLe1]
    rw [merkleHash_split H hGe2, hSub]
    split
    · next hLeft =>
        rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
        conv => lhs; unfold evalConsistencyRev
        simp only [hEq, hNotBad, ↓reduceIte, hLeft]
        have hLenTake : (xs.take (splitPoint xs.length)).length = splitPoint xs.length := by
          simp [List.length_take]; omega
        have hTakeTake : (xs.take (splitPoint xs.length)).take m = xs.take m :=
          list_take_take_le xs hLeft
        have ih := evalConsistencyRev_complete H (xs.take (splitPoint xs.length)) m whole seed
          hmPos (by omega) (fun hw => by rw [hTakeTake]; exact hSeed hw)
        rw [hLenTake, hTakeTake] at ih
        rw [ih]
        rfl
    · next hRight =>
        rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
        conv => lhs; unfold evalConsistencyRev
        simp only [hEq, hNotBad, ↓reduceIte, hRight]
        have hLenDrop : (xs.drop (splitPoint xs.length)).length = xs.length - splitPoint xs.length :=
          List.length_drop
        have hmSubPos : 0 < m - splitPoint xs.length := by omega
        have hmSubLe : m - splitPoint xs.length ≤ (xs.drop (splitPoint xs.length)).length := by omega
        have ih := evalConsistencyRev_complete H (xs.drop (splitPoint xs.length))
          (m - splitPoint xs.length) false seed hmSubPos hmSubLe (fun hw => by cases hw)
        rw [hLenDrop] at ih
        have hPrefixLen : (xs.take m).length = m := by simp [List.length_take]; omega
        have hPrefixGe2 : 2 ≤ (xs.take m).length := by omega
        have hSplitPrefix : splitPoint (xs.take m).length = splitPoint xs.length := by
          rw [hPrefixLen]
          exact splitPoint_prefix_eq hGe2 (by omega) hmLe
        have hPrefixSplit : merkleHash H (xs.take m) =
            H.node (merkleHash H (xs.take (splitPoint xs.length)))
              (merkleHash H ((xs.drop (splitPoint xs.length)).take (m - splitPoint xs.length))) := by
          rw [merkleHash_split H hPrefixGe2, hSplitPrefix,
            list_take_take_le xs (by omega), list_take_drop_eq xs]
        rw [ih, hPrefixSplit]
        rfl
termination_by xs.length
decreasing_by
  · have := splitPoint_lt (n := xs.length) hGe2
    omega
  · have := splitPoint_pos (n := xs.length) hGe2
    omega

/-- Consistency completeness: every RFC 9162 `subproof` for `0 < m ≤ xs.length`
reconstructs `(merkleHash H (xs.take m), merkleHash H xs)`. -/
theorem consistency_complete {D : Type} (H : HashAlg D)
    (xs : List D) (m : Nat) (hmPos : 0 < m) (hmLe : m ≤ xs.length) :
    evalConsistency H m xs.length (merkleHash H (xs.take m)) (subproof H xs m true) =
      some (merkleHash H (xs.take m), merkleHash H xs) :=
  evalConsistencyRev_complete H xs m true (merkleHash H (xs.take m)) hmPos hmLe (fun _ => rfl)

private theorem evalConsistencyRev_sound_root {D : Type} (H : HashAlg D) (isLeaf : D → Prop)
    (hCF : CollisionFree H isLeaf)
    (xs : List D) (m : Nat) (whole : Bool) (seed oldR : D) (revProof : List D)
    (hmPos : 0 < m) (hmLe : m ≤ xs.length)
    (hEval : evalConsistencyRev H m xs.length seed whole revProof =
      some (oldR, merkleHash H xs)) :
    oldR = merkleHash H (xs.take m) := by
  by_cases hEq : m = xs.length
  · subst hEq
    have hTakeAll : xs.take xs.length = xs := List.take_length
    unfold evalConsistencyRev at hEval
    have hNe0 : xs.length ≠ 0 := by omega
    simp only [↓reduceIte, hNe0] at hEval
    cases whole with
    | true =>
        simp only [↓reduceIte] at hEval
        by_cases hEmpty : revProof.isEmpty = true
        · simp only [hEmpty, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hEval
          rw [hTakeAll, ← hEval.1, hEval.2]
        · simp [hEmpty] at hEval
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hEval
        cases revProof with
        | nil => cases hEval
        | cons sub tail =>
            cases tail with
            | nil =>
                simp only [Option.some.injEq, Prod.mk.injEq] at hEval
                rw [hTakeAll, ← hEval.1, hEval.2]
            | cons _ _ => cases hEval
  · have hGe2 : 2 ≤ xs.length := by omega
    have hNotBad : ¬ (xs.length ≤ 1 ∨ m = 0 ∨ xs.length < m) := by omega
    have hkPos : 0 < splitPoint xs.length := splitPoint_pos hGe2
    have hkLt : splitPoint xs.length < xs.length := splitPoint_lt hGe2
    rw [merkleHash_split H hGe2] at hEval
    unfold evalConsistencyRev at hEval
    simp only [hEq, hNotBad, ↓reduceIte] at hEval
    cases revProof with
    | nil => cases hEval
    | cons sib rest =>
        simp only at hEval
        by_cases hLeft : m ≤ splitPoint xs.length
        · simp only [hLeft, ↓reduceIte, Option.map_eq_some_iff] at hEval
          rcases hEval with ⟨p, hSub, hPairEq⟩
          have hOld : p.1 = oldR := congrArg Prod.fst hPairEq
          have hNew : H.node p.2 sib =
              H.node (merkleHash H (xs.take (splitPoint xs.length)))
                (merkleHash H (xs.drop (splitPoint xs.length))) :=
            congrArg Prod.snd hPairEq
          obtain ⟨hLeftEq, _⟩ := hCF.node_inj hNew
          have hLenTake : (xs.take (splitPoint xs.length)).length = splitPoint xs.length := by
            simp [List.length_take]; omega
          have hTakeTake : (xs.take (splitPoint xs.length)).take m = xs.take m :=
            list_take_take_le xs hLeft
          have hSub' : evalConsistencyRev H m (xs.take (splitPoint xs.length)).length seed whole
              rest = some (p.1, merkleHash H (xs.take (splitPoint xs.length))) := by
            rw [hLenTake, ← hLeftEq]
            exact hSub
          have ih := evalConsistencyRev_sound_root H isLeaf hCF
            (xs.take (splitPoint xs.length)) m whole seed p.1 rest hmPos (by omega) hSub'
          rw [← hOld, ih, hTakeTake]
        · simp only [hLeft, ↓reduceIte, Option.map_eq_some_iff] at hEval
          rcases hEval with ⟨p, hSub, hPairEq⟩
          have hOld : H.node sib p.1 = oldR := congrArg Prod.fst hPairEq
          have hNew : H.node sib p.2 =
              H.node (merkleHash H (xs.take (splitPoint xs.length)))
                (merkleHash H (xs.drop (splitPoint xs.length))) :=
            congrArg Prod.snd hPairEq
          obtain ⟨hSibEq, hRightEq⟩ := hCF.node_inj hNew
          have hLenDrop : (xs.drop (splitPoint xs.length)).length = xs.length - splitPoint xs.length :=
            List.length_drop
          have hSub' : evalConsistencyRev H (m - splitPoint xs.length)
              (xs.drop (splitPoint xs.length)).length seed false rest =
              some (p.1, merkleHash H (xs.drop (splitPoint xs.length))) := by
            rw [hLenDrop, ← hRightEq]
            exact hSub
          have ih := evalConsistencyRev_sound_root H isLeaf hCF
            (xs.drop (splitPoint xs.length)) (m - splitPoint xs.length) false seed p.1 rest
            (by omega) (by omega) hSub'
          have hPrefixLen : (xs.take m).length = m := by simp [List.length_take]; omega
          have hPrefixGe2 : 2 ≤ (xs.take m).length := by omega
          have hSplitPrefix : splitPoint (xs.take m).length = splitPoint xs.length := by
            rw [hPrefixLen]
            exact splitPoint_prefix_eq hGe2 (by omega) hmLe
          rw [merkleHash_split H hPrefixGe2, hSplitPrefix,
            list_take_take_le xs (by omega), list_take_drop_eq xs,
            ← hOld, hSibEq, ih]
termination_by xs.length
decreasing_by
  · have := splitPoint_lt (n := xs.length) hGe2
    simp [List.length_take]; omega
  · have := splitPoint_pos (n := xs.length) hGe2
    simp [List.length_drop]; omega

/-- Consistency soundness: under collision resistance and domain separation,
a verified consistency proof between `ys` (size `m`) and `xs` (size `n`,
`0 < m ≤ n`) proves `xs.take m = ys`, hence `xs` is an append-only extension
of `ys`. -/
theorem consistency_sound_prefix {D : Type} (H : HashAlg D) (isLeaf : D → Prop)
    (hCF : CollisionFree H isLeaf)
    (ys xs : List D)
    (hYs : ∀ y ∈ ys, isLeaf y)
    (hXs : ∀ x ∈ xs, isLeaf x)
    (hPos : 0 < ys.length)
    (hLe : ys.length ≤ xs.length)
    (proof : List D)
    (hEval : evalConsistency H ys.length xs.length (merkleHash H ys) proof =
      some (merkleHash H ys, merkleHash H xs)) :
    xs.take ys.length = ys ∧ ∃ suffix : List D, xs = ys ++ suffix := by
  have hRootEq : merkleHash H ys = merkleHash H (xs.take ys.length) :=
    evalConsistencyRev_sound_root H isLeaf hCF xs ys.length true
      (merkleHash H ys) (merkleHash H ys) proof.reverse hPos hLe hEval
  have hTakeEq : ys = xs.take ys.length :=
    merkleHash_injective H isLeaf hCF ys (xs.take ys.length) hYs
      (fun x hx => hXs x (mem_take_of_mem hx)) hRootEq
  refine ⟨hTakeEq.symm, xs.drop ys.length, ?_⟩
  have hSplit := (List.take_append_drop ys.length xs).symm
  rw [← hTakeEq] at hSplit
  exact hSplit

/-- Power-of-two consistency proof splicing (`titania::tree::try_splice`):
for any power-of-two intermediate size `k` with `0 < m < k < xs.length`,
concatenating the minimal proof for `m -> k` with `k -> xs.length` yields the
exact minimal consistency proof for `m -> xs.length`. -/
theorem consistency_splice_pow2 {D : Type} (H : HashAlg D)
    (xs : List D) (m k : Nat)
    (hmPos : 0 < m) (hmk : m < k) (hkn : k < xs.length) (hPow : IsPow2 k) :
    subproof H (xs.take k) m true ++ subproof H xs k true = subproof H xs m true := by
  have hGe2 : 2 ≤ xs.length := by omega
  have hNotLe1 : ¬ (xs.length ≤ 1) := by omega
  have hkNe : k ≠ xs.length := by omega
  have hmNe : m ≠ xs.length := by omega
  have hSLt : splitPoint xs.length < xs.length := splitPoint_lt hGe2
  have hkLeS : k ≤ splitPoint xs.length := splitPoint_maximal hGe2 hPow hkn
  have hmLeS : m ≤ splitPoint xs.length := by omega
  have hSubK : subproof H xs k true =
      subproof H (xs.take (splitPoint xs.length)) k true ++
        [merkleHash H (xs.drop (splitPoint xs.length))] := by
    conv => lhs; unfold subproof
    simp [hkNe, hNotLe1, hkLeS]
  have hSubM : subproof H xs m true =
      subproof H (xs.take (splitPoint xs.length)) m true ++
        [merkleHash H (xs.drop (splitPoint xs.length))] := by
    conv => lhs; unfold subproof
    simp [hmNe, hNotLe1, hmLeS]
  rw [hSubK, hSubM, ← List.append_assoc]
  congr 1
  by_cases hkEqS : k = splitPoint xs.length
  · subst hkEqS
    have hLenTake : (xs.take (splitPoint xs.length)).length = splitPoint xs.length := by
      simp [List.length_take]; omega
    have hEmpty : subproof H (xs.take (splitPoint xs.length)) (splitPoint xs.length) true = [] := by
      unfold subproof
      simp [hLenTake]
    simp [hEmpty]
  · have hLenTake : (xs.take (splitPoint xs.length)).length = splitPoint xs.length := by
      simp [List.length_take]; omega
    have hTakeTake : (xs.take (splitPoint xs.length)).take k = xs.take k :=
      list_take_take_le xs hkLeS
    have ih := consistency_splice_pow2 H (xs.take (splitPoint xs.length)) m k hmPos hmk
      (by omega) hPow
    rw [hTakeTake] at ih
    exact ih
termination_by xs.length
decreasing_by
  have := splitPoint_lt (n := xs.length) hGe2
  simp [List.length_take]; omega

/-- End-to-end bridge to `Merci.Ledger.Protocol.Extends`: given an injective
leaf hash into a collision-free RFC 9162 hash algebra, a verified consistency
proof from `oldLog` to `newLog` implies `Protocol.Extends oldLog newLog`. -/
theorem ledger_consistency_implies_extends {Id Payload D : Type}
    (H : HashAlg D)
    (leafHash : Merci.Ledger.Protocol.Entry Id Payload → D)
    (hCF : CollisionFree H (fun d => ∃ e, leafHash e = d))
    (hLeafInj : ∀ {e1 e2}, leafHash e1 = leafHash e2 → e1 = e2)
    (oldLog newLog : Merci.Ledger.Protocol.Log Id Payload)
    (hPos : 0 < oldLog.length)
    (hLe : oldLog.length ≤ newLog.length)
    (proof : List D)
    (hEval : evalConsistency H oldLog.length newLog.length
      (merkleHash H (oldLog.map leafHash)) proof =
      some (merkleHash H (oldLog.map leafHash), merkleHash H (newLog.map leafHash))) :
    Merci.Ledger.Protocol.Extends oldLog newLog := by
  have hMapTake : (newLog.map leafHash).take oldLog.length = oldLog.map leafHash := by
    have hRes := consistency_sound_prefix H (fun d => ∃ e, leafHash e = d) hCF
      (oldLog.map leafHash) (newLog.map leafHash)
      (by intro d hd; rcases List.mem_map.mp hd with ⟨e, _, rfl⟩; exact ⟨e, rfl⟩)
      (by intro d hd; rcases List.mem_map.mp hd with ⟨e, _, rfl⟩; exact ⟨e, rfl⟩)
      (by simpa using hPos) (by simpa using hLe) proof (by simpa using hEval)
    simpa using hRes.1
  have hMapEq : (newLog.take oldLog.length).map leafHash = oldLog.map leafHash := by
    simpa [List.map_take] using hMapTake
  have hPrefixEq : newLog.take oldLog.length = oldLog := by
    have hInjList : ∀ {a b : List (Merci.Ledger.Protocol.Entry Id Payload)},
        a.map leafHash = b.map leafHash → a = b := by
      intro a
      induction a with
      | nil =>
          intro b h
          cases b with
          | nil => rfl
          | cons _ _ => cases h
      | cons x xs ih =>
          intro b h
          cases b with
          | nil => cases h
          | cons y ys =>
              injection h with hHead hTail
              rw [hLeafInj hHead, ih hTail]
    exact hInjList hMapEq
  refine ⟨newLog.drop oldLog.length, ?_⟩
  have hSplit := (List.take_append_drop oldLog.length newLog).symm
  rw [hPrefixEq] at hSplit
  exact hSplit

/-- Forged-leaf rejection: under collision resistance, no proof can verify a
leaf `leaf ≠ xs[idx]` at position `idx` against `merkleHash H xs`. -/
theorem inclusion_rejects_forged_leaf {D : Type} (H : HashAlg D) (isLeaf : D → Prop)
    (hCF : CollisionFree H isLeaf)
    (xs : List D) (leaf : D) (idx : Nat) (proof : List D)
    (hIdx : idx < xs.length) (hNe : leaf ≠ xs[idx]'hIdx) :
    evalInclusion H leaf idx xs.length proof ≠ some (merkleHash H xs) :=
  fun hEval => hNe (inclusion_sound H isLeaf hCF xs leaf idx proof hIdx hEval)

/-- Fork rejection: under collision resistance and domain separation, if two
leaf sequences `ys` and `xs` (`0 < ys.length ≤ xs.length`) disagree at any
shared leaf index `i`, no consistency proof can verify between their roots. -/
theorem consistency_rejects_fork {D : Type} (H : HashAlg D) (isLeaf : D → Prop)
    (hCF : CollisionFree H isLeaf)
    (ys xs : List D)
    (hYs : ∀ y ∈ ys, isLeaf y)
    (hXs : ∀ x ∈ xs, isLeaf x)
    (hPos : 0 < ys.length)
    (hLe : ys.length ≤ xs.length)
    (i : Nat) (a b : D)
    (ha : ys[i]? = some a) (hb : xs[i]? = some b) (hNe : a ≠ b)
    (proof : List D) :
    evalConsistency H ys.length xs.length (merkleHash H ys) proof ≠
      some (merkleHash H ys, merkleHash H xs) := by
  intro hEval
  obtain ⟨_, suffix, hExt⟩ :=
    consistency_sound_prefix H isLeaf hCF ys xs hYs hXs hPos hLe proof hEval
  have hi : i < ys.length := by
    by_cases hLt : i < ys.length
    · exact hLt
    · have hGe : ys.length ≤ i := by omega
      rw [List.getElem?_eq_none hGe] at ha
      cases ha
  rw [hExt, List.getElem?_append_left hi, ha] at hb
  injection hb with hEq
  exact hNe hEq

-- Executable RFC 9162 bit-twiddling verifiers matching `titania::tree`.

private def shiftWhileEven (fn sn : Nat) : Nat × Nat :=
  if h : fn ≠ 0 ∧ fn % 2 = 0 then
    shiftWhileEven (fn / 2) (sn / 2)
  else
    (fn, sn)
termination_by fn
decreasing_by omega

private def verifyInclusionStep {D : Type} (H : HashAlg D)
    (fn sn : Nat) (acc : D) : List D → Option D
  | [] => if sn == 0 then some acc else none
  | sib :: rest =>
      if sn == 0 then
        none
      else if fn % 2 == 1 || fn == sn then
        let acc' := H.node sib acc
        let (fn', sn') := shiftWhileEven fn sn
        verifyInclusionStep H (fn' / 2) (sn' / 2) acc' rest
      else
        let acc' := H.node acc sib
        verifyInclusionStep H (fn / 2) (sn / 2) acc' rest

/-- Executable bit-level RFC 9162 inclusion verifier matching
`titania::tree::verify_inclusion`. -/
def verifyInclusionBits {D : Type} [BEq D] (H : HashAlg D)
    (leaf : D) (idx size : Nat) (root : D) (proof : List D) : Bool :=
  if size == 0 || idx >= size then
    false
  else
    match verifyInclusionStep H idx (size - 1) leaf proof with
    | some computed => computed == root
    | none => false

private def isPow2Bool (n : Nat) : Bool :=
  n != 0 && (n &&& (n - 1)) == 0

private def shiftTrailingOnes (fn sn : Nat) : Nat × Nat :=
  if h : fn % 2 = 1 then
    shiftTrailingOnes (fn / 2) (sn / 2)
  else
    (fn, sn)
termination_by fn
decreasing_by omega

private def verifyConsistencyStep {D : Type} (H : HashAlg D)
    (fn sn : Nat) (fr sr : D) : List D → Option (D × D)
  | [] => if sn == 0 then some (fr, sr) else none
  | sib :: rest =>
      if sn == 0 then
        none
      else if fn % 2 == 1 || fn == sn then
        let fr' := H.node sib fr
        let sr' := H.node sib sr
        let (fn', sn') := if fn % 2 == 0 then shiftWhileEven fn sn else (fn, sn)
        verifyConsistencyStep H (fn' / 2) (sn' / 2) fr' sr' rest
      else
        let sr' := H.node sr sib
        verifyConsistencyStep H (fn / 2) (sn / 2) fr sr' rest

/-- Executable bit-level RFC 9162 consistency verifier matching
`titania::tree::verify_consistency`. -/
def verifyConsistencyBits {D : Type} [BEq D] (H : HashAlg D)
    (earlierSize laterSize : Nat) (earlierRoot laterRoot : D) (proof : List D) : Bool :=
  if earlierSize == 0 || earlierSize >= laterSize then
    false
  else
    let init : Option (D × List D) :=
      if isPow2Bool earlierSize then
        some (earlierRoot, proof)
      else
        match proof with
        | [] => none
        | first :: rest => some (first, rest)
    match init with
    | none => false
    | some (seed, rest) =>
        let (fn, sn) := shiftTrailingOnes (earlierSize - 1) (laterSize - 1)
        match verifyConsistencyStep H fn sn seed seed rest with
        | some (fr, sr) => fr == earlierRoot && sr == laterRoot
        | none => false

-- Bit-level verifier equivalence proofs (`verifyInclusionBits` <-> `evalInclusion`,
-- `verifyConsistencyBits` <-> `evalConsistency`).

private theorem pow2_succ_eq (b : Nat) : 2 ^ (b + 1) = 2 * 2 ^ b := by
  rw [Nat.pow_succ, Nat.mul_comm]

private theorem pow2_sub_one_div2 (b : Nat) : (2 ^ (b + 1) - 1) / 2 = 2 ^ b - 1 := by
  have hPos : 0 < 2 ^ b := pow2_pos b
  have hEq : 2 ^ (b + 1) = 2 * 2 ^ b := pow2_succ_eq b
  omega

private theorem add_pow2_div2 (b x : Nat) : (2 ^ (b + 1) + x) / 2 = 2 ^ b + x / 2 := by
  have hEq : 2 ^ (b + 1) = 2 * 2 ^ b := pow2_succ_eq b
  omega

private theorem not_isPow2_between {b m : Nat} (hGt : 2 ^ b < m) (hLt : m < 2 ^ (b + 1)) :
    ¬ IsPow2 m := by
  rintro ⟨k, rfl⟩
  by_cases hLe : k ≤ b
  · have := Nat.pow_le_pow_right (n := 2) (by omega) hLe
    omega
  · have hGe : b + 1 ≤ k := by omega
    have := Nat.pow_le_pow_right (n := 2) (by omega) hGe
    omega

private theorem and_sub_one_two_pow (k : Nat) : (2 ^ k) &&& (2 ^ k - 1) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.testBit_two_pow_sub_one, Nat.zero_testBit]
  by_cases h : k = i
  · subst h; simp
  · simp [h]

private theorem div2_and_sub_one_of_even {k : Nat} (hk : 0 < k) :
    ((2 * k) &&& (2 * k - 1)) / 2 = k &&& (k - 1) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_div_two, Nat.testBit_and, Nat.testBit_and]
  have h1 : (2 * k).testBit (i + 1) = k.testBit i := by
    rw [← Nat.testBit_div_two]
    have : (2 * k) / 2 = k := by omega
    rw [this]
  have h2 : (2 * k - 1).testBit (i + 1) = (k - 1).testBit i := by
    rw [← Nat.testBit_div_two]
    have : (2 * k - 1) / 2 = k - 1 := by omega
    rw [this]
  rw [h1, h2]

private theorem isPow2_of_and_sub_one_eq_zero (n : Nat)
    (hPos : 0 < n) (hAnd : n &&& (n - 1) = 0) : IsPow2 n := by
  by_cases h1 : n = 1
  · subst h1; exact isPow2_one
  · by_cases hEven : n % 2 = 0
    · let k := n / 2
      have hkPos : 0 < k := by omega
      have hnEq : n = 2 * k := by omega
      rw [hnEq] at hAnd ⊢
      have hAndK : k &&& (k - 1) = 0 := by
        rw [← div2_and_sub_one_of_even hkPos, hAnd]
      have ih := isPow2_of_and_sub_one_eq_zero k hkPos hAndK
      exact isPow2_double ih
    · have hGe3 : 3 ≤ n := by omega
      have hDivPos : 0 < n / 2 := by omega
      have hSubDiv : (n - 1) / 2 = n / 2 := by omega
      have hAndDiv : (n &&& (n - 1)) / 2 = n / 2 := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_div_two, Nat.testBit_and, ← Nat.testBit_div_two, ← Nat.testBit_div_two,
          hSubDiv]
        cases (n / 2).testBit i <;> rfl
      rw [hAnd] at hAndDiv
      have : (0 : Nat) / 2 = 0 := rfl
      omega
termination_by n
decreasing_by omega

private theorem isPow2Bool_eq_true_iff (n : Nat) :
    isPow2Bool n = true ↔ IsPow2 n := by
  unfold isPow2Bool
  constructor
  · intro h
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
    exact isPow2_of_and_sub_one_eq_zero n (by omega) h.2
  · rintro ⟨k, rfl⟩
    have hPos : 0 < 2 ^ k := pow2_pos k
    have hNe : 2 ^ k ≠ 0 := by omega
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
    exact ⟨hNe, and_sub_one_two_pow k⟩

private theorem shiftWhileEven_of_odd {fn sn : Nat} (hOdd : fn % 2 = 1) :
    shiftWhileEven fn sn = (fn, sn) := by
  unfold shiftWhileEven
  have hNot : ¬ (fn ≠ 0 ∧ fn % 2 = 0) := by omega
  simp [hNot]

private theorem shiftWhileEven_two_pow (b : Nat) :
    shiftWhileEven (2 ^ b) (2 ^ b) = (1, 1) := by
  induction b with
  | zero =>
      unfold shiftWhileEven
      simp
  | succ b ih =>
      have hPos : 0 < 2 ^ b := pow2_pos b
      have hEq : 2 ^ (b + 1) = 2 * 2 ^ b := pow2_succ_eq b
      have hCond : 2 ^ (b + 1) ≠ 0 ∧ 2 ^ (b + 1) % 2 = 0 := by omega
      have hDiv : 2 ^ (b + 1) / 2 = 2 ^ b := by omega
      unfold shiftWhileEven
      rw [dif_pos hCond, hDiv]
      exact ih

private theorem shiftWhileEven_add_two_pow (b x : Nat)
    (hxPos : 0 < x) (hxLt : x < 2 ^ b) :
    ∃ t < b,
      shiftWhileEven (2 ^ b + x) (2 ^ b + x) =
        (2 ^ (b - t) + x / 2 ^ t, 2 ^ (b - t) + x / 2 ^ t) ∧
      shiftWhileEven x x = (x / 2 ^ t, x / 2 ^ t) ∧
      x / 2 ^ t < 2 ^ (b - t) := by
  induction b generalizing x with
  | zero =>
      have : 2 ^ 0 = 1 := rfl
      omega
  | succ b ih =>
      have hPow : 2 ^ (b + 1) = 2 * 2 ^ b := pow2_succ_eq b
      by_cases hOdd : x % 2 = 1
      · refine ⟨0, by omega, ?_, ?_, ?_⟩
        · have hOddSum : (2 ^ (b + 1) + x) % 2 = 1 := by omega
          simpa using shiftWhileEven_of_odd (sn := 2 ^ (b + 1) + x) hOddSum
        · simpa using shiftWhileEven_of_odd (sn := x) hOdd
        · simpa using hxLt
      · have hEven : x % 2 = 0 := by omega
        have hCondSum : 2 ^ (b + 1) + x ≠ 0 ∧ (2 ^ (b + 1) + x) % 2 = 0 := by omega
        have hCondX : x ≠ 0 ∧ x % 2 = 0 := by omega
        have hDivSum : (2 ^ (b + 1) + x) / 2 = 2 ^ b + x / 2 := add_pow2_div2 b x
        have hStepSum :
            shiftWhileEven (2 ^ (b + 1) + x) (2 ^ (b + 1) + x) =
              shiftWhileEven (2 ^ b + x / 2) (2 ^ b + x / 2) := by
          conv => lhs; unfold shiftWhileEven
          rw [dif_pos hCondSum, hDivSum]
        have hStepX : shiftWhileEven x x = shiftWhileEven (x / 2) (x / 2) := by
          conv => lhs; unfold shiftWhileEven
          rw [dif_pos hCondX]
        obtain ⟨t, htLt, hEqSum, hEqX, hLt⟩ := ih (x / 2) (by omega) (by omega)
        refine ⟨t + 1, by omega, ?_, ?_, ?_⟩
        · have hSub : b + 1 - (t + 1) = b - t := by omega
          have hDivPow : x / 2 ^ (t + 1) = x / 2 / 2 ^ t := by
            rw [pow2_succ_eq, Nat.div_div_eq_div_mul]
          rw [hStepSum, hEqSum, hSub, hDivPow]
        · have hDivPow : x / 2 ^ (t + 1) = x / 2 / 2 ^ t := by
            rw [pow2_succ_eq, Nat.div_div_eq_div_mul]
          rw [hStepX, hEqX, hDivPow]
        · have hSub : b + 1 - (t + 1) = b - t := by omega
          have hDivPow : x / 2 ^ (t + 1) = x / 2 / 2 ^ t := by
            rw [pow2_succ_eq, Nat.div_div_eq_div_mul]
          rw [hSub, hDivPow]
          exact hLt

private theorem reverse_cons_of_ne_nil {α : Type} (s : α) (rest : List α) (hNe : rest ≠ []) :
    ∃ sib revTail,
      rest.reverse = sib :: revTail ∧
      (s :: rest).reverse = sib :: (revTail ++ [s]) ∧
      (revTail ++ [s]).reverse = s :: revTail.reverse := by
  have hRevNe : rest.reverse ≠ [] := by
    intro h
    have := congrArg List.reverse h
    simp at this
    exact hNe this
  cases hEq : rest.reverse with
  | nil => exact absurd hEq hRevNe
  | cons sib revTail =>
      refine ⟨sib, revTail, rfl, ?_, ?_⟩
      · simp [List.reverse_cons, hEq]
      · simp [List.reverse_append]

private theorem verifyInclusionStep_left_split {D : Type} (H : HashAlg D)
    (proof : List D) (b fn sn : Nat) (acc : D)
    (hFn : fn < 2 ^ b) (hSnLo : 2 ^ b ≤ sn) (hSnHi : sn < 2 ^ (b + 1)) :
    verifyInclusionStep H fn sn acc proof =
      match proof.reverse with
      | [] => none
      | sib :: revRest =>
          (verifyInclusionStep H fn (2 ^ b - 1) acc revRest.reverse).map fun left =>
            H.node left sib := by
  induction proof generalizing b fn sn acc with
  | nil =>
      have hPos : 0 < 2 ^ b := pow2_pos b
      have hSnNe : (sn == 0) = false := beq_false_of_ne (by omega)
      simp [verifyInclusionStep, hSnNe]
  | cons s rest ih =>
      cases b with
      | zero =>
          have hFn0 : fn = 0 := by
            have : 2 ^ 0 = 1 := rfl
            omega
          have hSn1 : sn = 1 := by
            have : 2 ^ 0 = 1 := rfl
            have : 2 ^ 1 = 2 := rfl
            omega
          subst hFn0; subst hSn1
          cases rest with
          | nil =>
              simp [verifyInclusionStep]
          | cons s2 rest2 =>
              obtain ⟨sib, revTail, _, hRevEq, hTailRev⟩ :=
                reverse_cons_of_ne_nil s (s2 :: rest2) (by simp)
              rw [hRevEq]; dsimp only; rw [hTailRev]
              simp [verifyInclusionStep]
      | succ b' =>
          have hPow : 2 ^ (b' + 1) = 2 * 2 ^ b' := pow2_succ_eq b'
          have hPow2 : 2 ^ (b' + 2) = 2 * 2 ^ (b' + 1) := pow2_succ_eq (b' + 1)
          have hPos : 0 < 2 ^ b' := pow2_pos b'
          have hSnNe : (sn == 0) = false := beq_false_of_ne (by omega)
          have hFnNeSn : (fn == sn) = false := beq_false_of_ne (by omega)
          have hBoundNe : (2 ^ (b' + 1) - 1 == 0) = false := beq_false_of_ne (by omega)
          have hDivBound : (2 ^ (b' + 1) - 1) / 2 = 2 ^ b' - 1 := pow2_sub_one_div2 b'
          have hCondEq :
              (fn % 2 == 1 || fn == 2 ^ (b' + 1) - 1) = (fn % 2 == 1) := by
            by_cases hOdd : fn % 2 = 1
            · simp [hOdd]
            · have hNeBound : fn ≠ 2 ^ (b' + 1) - 1 := by omega
              simp [hOdd, hNeBound]
          cases rest with
          | nil =>
              have hSnDivNe : (sn / 2 == 0) = false := beq_false_of_ne (by omega)
              by_cases hOdd : fn % 2 = 1
              · have hOddBool : (fn % 2 == 1) = true := by simp [hOdd]
                conv => lhs; unfold verifyInclusionStep
                simp only [hSnNe, hFnNeSn, hOddBool, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
                rw [shiftWhileEven_of_odd hOdd]
                simp [verifyInclusionStep, hSnDivNe, hBoundNe]
              · have hOddBool : (fn % 2 == 1) = false := beq_false_of_ne hOdd
                conv => lhs; unfold verifyInclusionStep
                simp only [hSnNe, hFnNeSn, hOddBool, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
                simp [verifyInclusionStep, hSnDivNe, hBoundNe]
          | cons s2 rest2 =>
              obtain ⟨sib, revTail, hRestRev, hRevEq, hTailRev⟩ :=
                reverse_cons_of_ne_nil s (s2 :: rest2) (by simp)
              rw [hRevEq]; dsimp only; rw [hTailRev]
              have hLhs :
                  verifyInclusionStep H fn sn acc (s :: s2 :: rest2) =
                    if fn % 2 == 1 then
                      verifyInclusionStep H (fn / 2) (sn / 2) (H.node s acc) (s2 :: rest2)
                    else
                      verifyInclusionStep H (fn / 2) (sn / 2) (H.node acc s) (s2 :: rest2) := by
                conv => lhs; unfold verifyInclusionStep
                simp only [hSnNe, hFnNeSn, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
                split
                · next hOdd =>
                    have hOddEq : fn % 2 = 1 := by simpa using hOdd
                    rw [shiftWhileEven_of_odd hOddEq]
                · rfl
              have hRhs :
                  verifyInclusionStep H fn (2 ^ (b' + 1) - 1) acc (s :: revTail.reverse) =
                    if fn % 2 == 1 then
                      verifyInclusionStep H (fn / 2) (2 ^ b' - 1) (H.node s acc) revTail.reverse
                    else
                      verifyInclusionStep H (fn / 2) (2 ^ b' - 1) (H.node acc s) revTail.reverse := by
                conv => lhs; unfold verifyInclusionStep
                simp only [hBoundNe, hCondEq, Bool.false_eq_true, ↓reduceIte]
                split
                · next hOdd =>
                    have hOddEq : fn % 2 = 1 := by simpa using hOdd
                    rw [shiftWhileEven_of_odd hOddEq, hDivBound]
                · rw [hDivBound]
              rw [hLhs, hRhs]
              split
              · have hIh := ih b' (fn / 2) (sn / 2) (H.node s acc)
                  (by omega) (by omega) (by omega)
                rw [hRestRev] at hIh
                exact hIh
              · have hIh := ih b' (fn / 2) (sn / 2) (H.node acc s)
                  (by omega) (by omega) (by omega)
                rw [hRestRev] at hIh
                exact hIh

private theorem verifyInclusionStep_right_split {D : Type} (H : HashAlg D)
    (proof : List D) (b fn0 sn0 : Nat) (acc : D)
    (hLe : fn0 ≤ sn0) (hLt : sn0 < 2 ^ b) :
    verifyInclusionStep H (2 ^ b + fn0) (2 ^ b + sn0) acc proof =
      match proof.reverse with
      | [] => none
      | sib :: revRest =>
          (verifyInclusionStep H fn0 sn0 acc revRest.reverse).map fun right =>
            H.node sib right := by
  induction proof generalizing b fn0 sn0 acc with
  | nil =>
      have hPos : 0 < 2 ^ b := pow2_pos b
      have hSnNe : (2 ^ b + sn0 == 0) = false := beq_false_of_ne (by omega)
      simp [verifyInclusionStep, hSnNe]
  | cons s rest ih =>
      by_cases hSn0 : sn0 = 0
      · have hFn0 : fn0 = 0 := by omega
        subst hFn0; subst hSn0
        have hPos : 0 < 2 ^ b := pow2_pos b
        have hSnNe : (2 ^ b == 0) = false := beq_false_of_ne (by omega)
        have hStep :
            verifyInclusionStep H (2 ^ b + 0) (2 ^ b + 0) acc (s :: rest) =
              verifyInclusionStep H 0 0 (H.node s acc) rest := by
          conv => lhs; unfold verifyInclusionStep
          simp only [Nat.add_zero, hSnNe, beq_self_eq_true, Bool.or_true,
            Bool.false_eq_true, ↓reduceIte]
          rw [shiftWhileEven_two_pow b]
          rfl
        rw [hStep]
        cases rest with
        | nil =>
            simp [verifyInclusionStep]
        | cons s2 rest2 =>
            obtain ⟨sib, revTail, _, hRevEq, hTailRev⟩ :=
              reverse_cons_of_ne_nil s (s2 :: rest2) (by simp)
            rw [hRevEq]; dsimp only; rw [hTailRev]
            simp [verifyInclusionStep]
      · have hSnPos : 0 < sn0 := by omega
        have hbPos : 0 < b := by
          cases b with
          | zero =>
              have : 2 ^ 0 = 1 := rfl
              omega
          | succ _ => omega
        obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
        have hPow : 2 ^ (b' + 1) = 2 * 2 ^ b' := pow2_succ_eq b'
        have hPos' : 0 < 2 ^ b' := pow2_pos b'
        have hSnNe : (2 ^ (b' + 1) + sn0 == 0) = false := beq_false_of_ne (by omega)
        have hSn0Ne : (sn0 == 0) = false := beq_false_of_ne (by omega)
        have hModEq : (2 ^ (b' + 1) + fn0) % 2 = fn0 % 2 := by omega
        have hEqEq : (2 ^ (b' + 1) + fn0 == 2 ^ (b' + 1) + sn0) = (fn0 == sn0) := by
          by_cases h : fn0 = sn0
          · subst h; simp
          · have h2 : 2 ^ (b' + 1) + fn0 ≠ 2 ^ (b' + 1) + sn0 := by omega
            rw [beq_false_of_ne h, beq_false_of_ne h2]
        by_cases hOdd : fn0 % 2 = 1
        · have hOddSum : (2 ^ (b' + 1) + fn0) % 2 = 1 := by omega
          have hLhs :
              verifyInclusionStep H (2 ^ (b' + 1) + fn0) (2 ^ (b' + 1) + sn0) acc (s :: rest) =
                verifyInclusionStep H (2 ^ b' + fn0 / 2) (2 ^ b' + sn0 / 2) (H.node s acc) rest := by
            conv => lhs; unfold verifyInclusionStep
            simp only [hSnNe, hOddSum, beq_self_eq_true, Bool.true_or,
              Bool.false_eq_true, ↓reduceIte]
            rw [shiftWhileEven_of_odd hOddSum, add_pow2_div2 b' fn0, add_pow2_div2 b' sn0]
          cases rest with
          | nil =>
              rw [hLhs]
              have hNe1 : (2 ^ b' + sn0 / 2 == 0) = false := beq_false_of_ne (by omega)
              simp [verifyInclusionStep, hNe1, hSn0Ne]
          | cons s2 rest2 =>
              obtain ⟨sib, revTail, hRestRev, hRevEq, hTailRev⟩ :=
                reverse_cons_of_ne_nil s (s2 :: rest2) (by simp)
              rw [hLhs, hRevEq]; dsimp only; rw [hTailRev]
              have hRhs :
                  verifyInclusionStep H fn0 sn0 acc (s :: revTail.reverse) =
                    verifyInclusionStep H (fn0 / 2) (sn0 / 2) (H.node s acc) revTail.reverse := by
                conv => lhs; unfold verifyInclusionStep
                simp only [hSn0Ne, hOdd, beq_self_eq_true, Bool.true_or,
                  Bool.false_eq_true, ↓reduceIte]
                rw [shiftWhileEven_of_odd hOdd]
              rw [hRhs]
              have hIh := ih b' (fn0 / 2) (sn0 / 2) (H.node s acc) (by omega) (by omega)
              rw [hRestRev] at hIh
              exact hIh
        · by_cases hEq : fn0 = sn0
          · subst hEq
            obtain ⟨t, htLt, hShiftSum, hShift0, hDivLt⟩ :=
              shiftWhileEven_add_two_pow (b' + 1) fn0 hSnPos hLt
            have hBtPos : 0 < b' + 1 - t := by omega
            obtain ⟨d, hdEq⟩ : ∃ d, b' + 1 - t = d + 1 := ⟨b' - t, by omega⟩
            have hPosD : 0 < 2 ^ d := pow2_pos d
            have hPowD : 2 ^ (d + 1) = 2 * 2 ^ d := pow2_succ_eq d
            have hDivSum :
                (2 ^ (b' + 1 - t) + fn0 / 2 ^ t) / 2 = 2 ^ d + (fn0 / 2 ^ t) / 2 := by
              rw [hdEq, add_pow2_div2]
            have hLhs :
                verifyInclusionStep H (2 ^ (b' + 1) + fn0) (2 ^ (b' + 1) + fn0) acc (s :: rest) =
                  verifyInclusionStep H (2 ^ d + (fn0 / 2 ^ t) / 2) (2 ^ d + (fn0 / 2 ^ t) / 2)
                    (H.node s acc) rest := by
              conv => lhs; unfold verifyInclusionStep
              simp only [hSnNe, beq_self_eq_true, Bool.or_true, Bool.false_eq_true, ↓reduceIte]
              rw [hShiftSum]
              simp only [hDivSum]
            cases rest with
            | nil =>
                rw [hLhs]
                have hNe1 : (2 ^ d + (fn0 / 2 ^ t) / 2 == 0) = false :=
                  beq_false_of_ne (Nat.ne_of_gt (Nat.add_pos_left hPosD _))
                simp [verifyInclusionStep, hNe1, hSn0Ne]
            | cons s2 rest2 =>
                obtain ⟨sib, revTail, hRestRev, hRevEq, hTailRev⟩ :=
                  reverse_cons_of_ne_nil s (s2 :: rest2) (by simp)
                rw [hLhs, hRevEq]; dsimp only; rw [hTailRev]
                have hRhs :
                    verifyInclusionStep H fn0 fn0 acc (s :: revTail.reverse) =
                      verifyInclusionStep H ((fn0 / 2 ^ t) / 2) ((fn0 / 2 ^ t) / 2)
                        (H.node s acc) revTail.reverse := by
                  conv => lhs; unfold verifyInclusionStep
                  simp only [hSn0Ne, beq_self_eq_true, Bool.or_true, Bool.false_eq_true, ↓reduceIte]
                  rw [hShift0]
                rw [hRhs]
                have hDivLt2 : (fn0 / 2 ^ t) / 2 < 2 ^ d := by
                  rw [hdEq, hPowD] at hDivLt
                  omega
                have hIh := ih d ((fn0 / 2 ^ t) / 2) ((fn0 / 2 ^ t) / 2) (H.node s acc)
                  (by omega) hDivLt2
                rw [hRestRev] at hIh
                exact hIh
          · have hMod0 : (fn0 % 2 == 1) = false := beq_false_of_ne hOdd
            have hEqFalse : (fn0 == sn0) = false := beq_false_of_ne hEq
            have hLhs :
                verifyInclusionStep H (2 ^ (b' + 1) + fn0) (2 ^ (b' + 1) + sn0) acc (s :: rest) =
                  verifyInclusionStep H (2 ^ b' + fn0 / 2) (2 ^ b' + sn0 / 2) (H.node acc s) rest := by
              conv => lhs; unfold verifyInclusionStep
              simp only [hSnNe, hModEq, hEqEq, hMod0, hEqFalse, Bool.or_self,
                Bool.false_eq_true, ↓reduceIte, add_pow2_div2]
            cases rest with
            | nil =>
                rw [hLhs]
                have hNe1 : (2 ^ b' + sn0 / 2 == 0) = false := beq_false_of_ne (by omega)
                simp [verifyInclusionStep, hNe1, hSn0Ne]
            | cons s2 rest2 =>
                obtain ⟨sib, revTail, hRestRev, hRevEq, hTailRev⟩ :=
                  reverse_cons_of_ne_nil s (s2 :: rest2) (by simp)
                rw [hLhs, hRevEq]; dsimp only; rw [hTailRev]
                have hRhs :
                    verifyInclusionStep H fn0 sn0 acc (s :: revTail.reverse) =
                      verifyInclusionStep H (fn0 / 2) (sn0 / 2) (H.node acc s) revTail.reverse := by
                  conv => lhs; unfold verifyInclusionStep
                  simp only [hSn0Ne, hMod0, hEqFalse, Bool.or_self,
                    Bool.false_eq_true, ↓reduceIte]
                rw [hRhs]
                have hIh := ih b' (fn0 / 2) (sn0 / 2) (H.node acc s) (by omega) (by omega)
                rw [hRestRev] at hIh
                exact hIh

private theorem verifyInclusionStep_eq_evalInclusionRev {D : Type} (H : HashAlg D)
    (leaf : D) (idx size : Nat) (proof : List D) (hIdx : idx < size) :
    verifyInclusionStep H idx (size - 1) leaf proof =
      evalInclusionRev H leaf idx size proof.reverse := by
  by_cases h1 : size = 1
  · subst h1
    have hIdx0 : idx = 0 := by omega
    subst hIdx0
    cases proof with
    | nil =>
        conv => rhs; unfold evalInclusionRev
        simp [verifyInclusionStep]
    | cons s rest =>
        conv => rhs; unfold evalInclusionRev
        simp [verifyInclusionStep]
  · have hGe2 : 2 ≤ size := by omega
    have h0 : size ≠ 0 := by omega
    obtain ⟨hkPos, hkLt, hkGe, ⟨b, hkEq⟩⟩ := splitPoint_spec hGe2
    have hPow2 : 2 ^ (b + 1) = 2 * 2 ^ b := pow2_succ_eq b
    by_cases hLeft : idx < splitPoint size
    · have hSplit := verifyInclusionStep_left_split H proof b idx (size - 1) leaf
        (by rw [← hkEq]; exact hLeft)
        (by rw [← hkEq]; omega)
        (by rw [hPow2, ← hkEq]; omega)
      rw [hSplit]
      conv => rhs; unfold evalInclusionRev
      simp only [h0, h1, ↓reduceIte, hLeft]
      cases hRev : proof.reverse with
      | nil => rfl
      | cons sib revRest =>
          dsimp only
          have ih := verifyInclusionStep_eq_evalInclusionRev H leaf idx (splitPoint size)
            revRest.reverse hLeft
          rw [List.reverse_reverse, hkEq] at ih
          rw [ih, ← hkEq]
    · have hGeK : splitPoint size ≤ idx := by omega
      have hIdxEq : idx = 2 ^ b + (idx - splitPoint size) := by omega
      have hSizeEq : size - 1 = 2 ^ b + (size - splitPoint size - 1) := by omega
      have hSplit := verifyInclusionStep_right_split H proof b
        (idx - splitPoint size) (size - splitPoint size - 1) leaf
        (by omega) (by rw [← hkEq]; omega)
      rw [← hIdxEq, ← hSizeEq] at hSplit
      rw [hSplit]
      conv => rhs; unfold evalInclusionRev
      simp only [h0, h1, ↓reduceIte, hLeft]
      cases hRev : proof.reverse with
      | nil => rfl
      | cons sib revRest =>
          dsimp only
          have ih := verifyInclusionStep_eq_evalInclusionRev H leaf
            (idx - splitPoint size) (size - splitPoint size) revRest.reverse (by omega)
          rw [List.reverse_reverse] at ih
          rw [ih]
termination_by size
decreasing_by
  · exact splitPoint_lt (n := size) hGe2
  · have := splitPoint_pos (n := size) hGe2; omega

private theorem evalInclusionRev_eq_none_of_ge {D : Type} (H : HashAlg D)
    (leaf : D) (idx size : Nat) (revProof : List D) (hGe : size ≤ idx) :
    evalInclusionRev H leaf idx size revProof = none := by
  unfold evalInclusionRev
  by_cases h0 : size = 0
  · simp [h0]
  · by_cases h1 : size = 1
    · have hIdxNe : idx ≠ 0 := by omega
      simp [h1, hIdxNe]
    · simp only [h0, h1, ↓reduceIte]
      cases revProof with
      | nil => rfl
      | cons sib rest =>
          have hGe2 : 2 ≤ size := by omega
          have hkLt : splitPoint size < size := splitPoint_lt hGe2
          have hNotLt : ¬ (idx < splitPoint size) := by omega
          simp only [hNotLt, ↓reduceIte]
          have ih := evalInclusionRev_eq_none_of_ge H leaf
            (idx - splitPoint size) (size - splitPoint size) rest (by omega)
          simp [ih]
termination_by size
decreasing_by
  have := splitPoint_pos (n := size) hGe2; omega

/-- Bit-level inclusion equivalence: the executable RFC 9162 bit-twiddling
verifier `verifyInclusionBits` accepts if and only if the structural evaluator
`evalInclusion` reconstructs `root`. -/
theorem verifyInclusionBits_iff_evalInclusion {D : Type} [BEq D] [LawfulBEq D]
    (H : HashAlg D) (leaf : D) (idx size : Nat) (root : D) (proof : List D) :
    verifyInclusionBits H leaf idx size root proof = true ↔
      evalInclusion H leaf idx size proof = some root := by
  unfold verifyInclusionBits evalInclusion
  by_cases hBad : size = 0 ∨ size ≤ idx
  · rcases hBad with rfl | hGe
    · unfold evalInclusionRev
      simp
    · have hCond : (size == 0 || decide (idx ≥ size)) = true := by
        have : decide (idx ≥ size) = true := by simp [hGe]
        simp [this]
      rw [hCond, evalInclusionRev_eq_none_of_ge H leaf idx size proof.reverse hGe]
      simp
  · have hIdx : idx < size := by omega
    have hSizeNe : (size == 0) = false := beq_false_of_ne (by omega)
    have hGeFalse : decide (idx ≥ size) = false := by
      simp only [decide_eq_false_iff_not]; omega
    simp only [hSizeNe, hGeFalse, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    rw [verifyInclusionStep_eq_evalInclusionRev H leaf idx size proof hIdx]
    cases evalInclusionRev H leaf idx size proof.reverse with
    | none => simp
    | some computed => simp

/-- Direct bit-level inclusion completeness: `verifyInclusionBits` accepts
every proof generated by `inclusionPath`. -/
theorem verifyInclusionBits_complete {D : Type} [BEq D] [LawfulBEq D]
    (H : HashAlg D) (xs : List D) (idx : Nat) (hIdx : idx < xs.length) :
    verifyInclusionBits H (xs[idx]'hIdx) idx xs.length (merkleHash H xs)
      (inclusionPath H xs idx) = true :=
  (verifyInclusionBits_iff_evalInclusion H (xs[idx]'hIdx) idx xs.length
    (merkleHash H xs) (inclusionPath H xs idx)).mpr
    (inclusion_complete H xs idx hIdx)

/-- Direct bit-level inclusion soundness: under collision resistance, any proof
accepted by `verifyInclusionBits` forces `leaf = xs[idx]`. -/
theorem verifyInclusionBits_sound {D : Type} [BEq D] [LawfulBEq D]
    (H : HashAlg D) (isLeaf : D → Prop) (hCF : CollisionFree H isLeaf)
    (xs : List D) (leaf : D) (idx : Nat) (proof : List D)
    (hIdx : idx < xs.length)
    (hVer : verifyInclusionBits H leaf idx xs.length (merkleHash H xs) proof = true) :
    leaf = xs[idx]'hIdx :=
  inclusion_sound H isLeaf hCF xs leaf idx proof hIdx
    ((verifyInclusionBits_iff_evalInclusion H leaf idx xs.length
      (merkleHash H xs) proof).mp hVer)

-- Consistency bit-level equivalence proofs.

private theorem verifyConsistencyStep_left_split {D : Type} (H : HashAlg D)
    (proof : List D) (b fn sn : Nat) (fr sr : D)
    (hFn : fn < 2 ^ b) (hSnLo : 2 ^ b ≤ sn) (hSnHi : sn < 2 ^ (b + 1)) :
    verifyConsistencyStep H fn sn fr sr proof =
      match proof.reverse with
      | [] => none
      | sib :: revRest =>
          (verifyConsistencyStep H fn (2 ^ b - 1) fr sr revRest.reverse).map fun p =>
            (p.1, H.node p.2 sib) := by
  induction proof generalizing b fn sn fr sr with
  | nil =>
      have hPos : 0 < 2 ^ b := pow2_pos b
      have hSnNe : (sn == 0) = false := beq_false_of_ne (by omega)
      simp [verifyConsistencyStep, hSnNe]
  | cons s rest ih =>
      cases b with
      | zero =>
          have hFn0 : fn = 0 := by
            have : 2 ^ 0 = 1 := rfl
            omega
          have hSn1 : sn = 1 := by
            have : 2 ^ 0 = 1 := rfl
            have : 2 ^ 1 = 2 := rfl
            omega
          subst hFn0; subst hSn1
          cases rest with
          | nil =>
              simp [verifyConsistencyStep]
          | cons s2 rest2 =>
              obtain ⟨sib, revTail, _, hRevEq, hTailRev⟩ :=
                reverse_cons_of_ne_nil s (s2 :: rest2) (by simp)
              rw [hRevEq]; dsimp only; rw [hTailRev]
              simp [verifyConsistencyStep]
      | succ b' =>
          have hPow : 2 ^ (b' + 1) = 2 * 2 ^ b' := pow2_succ_eq b'
          have hPow2 : 2 ^ (b' + 2) = 2 * 2 ^ (b' + 1) := pow2_succ_eq (b' + 1)
          have hPos : 0 < 2 ^ b' := pow2_pos b'
          have hSnNe : (sn == 0) = false := beq_false_of_ne (by omega)
          have hFnNeSn : (fn == sn) = false := beq_false_of_ne (by omega)
          have hBoundNe : (2 ^ (b' + 1) - 1 == 0) = false := beq_false_of_ne (by omega)
          have hDivBound : (2 ^ (b' + 1) - 1) / 2 = 2 ^ b' - 1 := pow2_sub_one_div2 b'
          have hCondEq :
              (fn % 2 == 1 || fn == 2 ^ (b' + 1) - 1) = (fn % 2 == 1) := by
            by_cases hOdd : fn % 2 = 1
            · simp [hOdd]
            · have hNeBound : fn ≠ 2 ^ (b' + 1) - 1 := by omega
              simp [hOdd, hNeBound]
          cases rest with
          | nil =>
              have hSnDivNe : (sn / 2 == 0) = false := beq_false_of_ne (by omega)
              by_cases hOdd : fn % 2 = 1
              · have hOddBool : (fn % 2 == 1) = true := by simp [hOdd]
                have hEvenFalse : (fn % 2 == 0) = false := beq_false_of_ne (by omega)
                conv => lhs; unfold verifyConsistencyStep
                simp only [hSnNe, hFnNeSn, hOddBool, hEvenFalse, Bool.or_false,
                  Bool.false_eq_true, ↓reduceIte]
                simp [verifyConsistencyStep, hSnDivNe, hBoundNe]
              · have hOddBool : (fn % 2 == 1) = false := beq_false_of_ne hOdd
                conv => lhs; unfold verifyConsistencyStep
                simp only [hSnNe, hFnNeSn, hOddBool, Bool.or_false,
                  Bool.false_eq_true, ↓reduceIte]
                simp [verifyConsistencyStep, hSnDivNe, hBoundNe]
          | cons s2 rest2 =>
              obtain ⟨sib, revTail, hRestRev, hRevEq, hTailRev⟩ :=
                reverse_cons_of_ne_nil s (s2 :: rest2) (by simp)
              rw [hRevEq]; dsimp only; rw [hTailRev]
              have hLhs :
                  verifyConsistencyStep H fn sn fr sr (s :: s2 :: rest2) =
                    if fn % 2 == 1 then
                      verifyConsistencyStep H (fn / 2) (sn / 2) (H.node s fr) (H.node s sr)
                        (s2 :: rest2)
                    else
                      verifyConsistencyStep H (fn / 2) (sn / 2) fr (H.node sr s) (s2 :: rest2) := by
                conv => lhs; unfold verifyConsistencyStep
                simp only [hSnNe, hFnNeSn, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
                split
                · next hOdd =>
                    have hOddEq : fn % 2 = 1 := by simpa using hOdd
                    have hEvenFalse : (fn % 2 == 0) = false := beq_false_of_ne (by omega)
                    simp [hEvenFalse]
                · rfl
              have hRhs :
                  verifyConsistencyStep H fn (2 ^ (b' + 1) - 1) fr sr (s :: revTail.reverse) =
                    if fn % 2 == 1 then
                      verifyConsistencyStep H (fn / 2) (2 ^ b' - 1) (H.node s fr) (H.node s sr)
                        revTail.reverse
                    else
                      verifyConsistencyStep H (fn / 2) (2 ^ b' - 1) fr (H.node sr s)
                        revTail.reverse := by
                conv => lhs; unfold verifyConsistencyStep
                simp only [hBoundNe, hCondEq, Bool.false_eq_true, ↓reduceIte]
                split
                · next hOdd =>
                    have hOddEq : fn % 2 = 1 := by simpa using hOdd
                    have hEvenFalse : (fn % 2 == 0) = false := beq_false_of_ne (by omega)
                    simp [hEvenFalse, hDivBound]
                · rw [hDivBound]
              rw [hLhs, hRhs]
              split
              · have hIh := ih b' (fn / 2) (sn / 2) (H.node s fr) (H.node s sr)
                  (by omega) (by omega) (by omega)
                rw [hRestRev] at hIh
                exact hIh
              · have hIh := ih b' (fn / 2) (sn / 2) fr (H.node sr s)
                  (by omega) (by omega) (by omega)
                rw [hRestRev] at hIh
                exact hIh

private theorem verifyConsistencyStep_right_split {D : Type} (H : HashAlg D)
    (proof : List D) (b fn0 sn0 : Nat) (fr sr : D)
    (hLe : fn0 ≤ sn0) (hLt : sn0 < 2 ^ b) :
    verifyConsistencyStep H (2 ^ b + fn0) (2 ^ b + sn0) fr sr proof =
      match proof.reverse with
      | [] => none
      | sib :: revRest =>
          (verifyConsistencyStep H fn0 sn0 fr sr revRest.reverse).map fun p =>
            (H.node sib p.1, H.node sib p.2) := by
  induction proof generalizing b fn0 sn0 fr sr with
  | nil =>
      have hPos : 0 < 2 ^ b := pow2_pos b
      have hSnNe : (2 ^ b + sn0 == 0) = false := beq_false_of_ne (by omega)
      simp [verifyConsistencyStep, hSnNe]
  | cons s rest ih =>
      by_cases hSn0 : sn0 = 0
      · have hFn0 : fn0 = 0 := by omega
        subst hFn0; subst hSn0
        have hPos : 0 < 2 ^ b := pow2_pos b
        have hSnNe : (2 ^ b == 0) = false := beq_false_of_ne (by omega)
        have hStep :
            verifyConsistencyStep H (2 ^ b + 0) (2 ^ b + 0) fr sr (s :: rest) =
              verifyConsistencyStep H 0 0 (H.node s fr) (H.node s sr) rest := by
          conv => lhs; unfold verifyConsistencyStep
          simp only [Nat.add_zero, hSnNe, beq_self_eq_true, Bool.or_true,
            Bool.false_eq_true, ↓reduceIte]
          cases b with
          | zero => simp
          | succ b' =>
              have hEven : (2 ^ (b' + 1) % 2 == 0) = true := by
                have := pow2_succ_eq b'
                simp only [beq_iff_eq]; omega
              simp only [hEven, ↓reduceIte]
              rw [shiftWhileEven_two_pow (b' + 1)]
              rfl
        rw [hStep]
        cases rest with
        | nil =>
            simp [verifyConsistencyStep]
        | cons s2 rest2 =>
            obtain ⟨sib, revTail, _, hRevEq, hTailRev⟩ :=
              reverse_cons_of_ne_nil s (s2 :: rest2) (by simp)
            rw [hRevEq]; dsimp only; rw [hTailRev]
            simp [verifyConsistencyStep]
      · have hSnPos : 0 < sn0 := by omega
        have hbPos : 0 < b := by
          cases b with
          | zero =>
              have : 2 ^ 0 = 1 := rfl
              omega
          | succ _ => omega
        obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
        have hPow : 2 ^ (b' + 1) = 2 * 2 ^ b' := pow2_succ_eq b'
        have hPos' : 0 < 2 ^ b' := pow2_pos b'
        have hSnNe : (2 ^ (b' + 1) + sn0 == 0) = false := beq_false_of_ne (by omega)
        have hSn0Ne : (sn0 == 0) = false := beq_false_of_ne (by omega)
        have hModEq : (2 ^ (b' + 1) + fn0) % 2 = fn0 % 2 := by omega
        have hEqEq : (2 ^ (b' + 1) + fn0 == 2 ^ (b' + 1) + sn0) = (fn0 == sn0) := by
          by_cases h : fn0 = sn0
          · subst h; simp
          · have h2 : 2 ^ (b' + 1) + fn0 ≠ 2 ^ (b' + 1) + sn0 := by omega
            rw [beq_false_of_ne h, beq_false_of_ne h2]
        by_cases hOdd : fn0 % 2 = 1
        · have hOddSum : (2 ^ (b' + 1) + fn0) % 2 = 1 := by omega
          have hOneNeZero : (1 == 0) = false := rfl
          have hLhs :
              verifyConsistencyStep H (2 ^ (b' + 1) + fn0) (2 ^ (b' + 1) + sn0) fr sr (s :: rest) =
                verifyConsistencyStep H (2 ^ b' + fn0 / 2) (2 ^ b' + sn0 / 2)
                  (H.node s fr) (H.node s sr) rest := by
            conv => lhs; unfold verifyConsistencyStep
            simp only [hSnNe, hOddSum, beq_self_eq_true, Bool.true_or, hOneNeZero,
              Bool.false_eq_true, ↓reduceIte]
            rw [add_pow2_div2 b' fn0, add_pow2_div2 b' sn0]
          cases rest with
          | nil =>
              rw [hLhs]
              have hNe1 : (2 ^ b' + sn0 / 2 == 0) = false := beq_false_of_ne (by omega)
              simp [verifyConsistencyStep, hNe1, hSn0Ne]
          | cons s2 rest2 =>
              obtain ⟨sib, revTail, hRestRev, hRevEq, hTailRev⟩ :=
                reverse_cons_of_ne_nil s (s2 :: rest2) (by simp)
              rw [hLhs, hRevEq]; dsimp only; rw [hTailRev]
              have hRhs :
                  verifyConsistencyStep H fn0 sn0 fr sr (s :: revTail.reverse) =
                    verifyConsistencyStep H (fn0 / 2) (sn0 / 2)
                      (H.node s fr) (H.node s sr) revTail.reverse := by
                conv => lhs; unfold verifyConsistencyStep
                simp only [hSn0Ne, hOdd, beq_self_eq_true, Bool.true_or, hOneNeZero,
                  Bool.false_eq_true, ↓reduceIte]
              rw [hRhs]
              have hIh := ih b' (fn0 / 2) (sn0 / 2) (H.node s fr) (H.node s sr)
                (by omega) (by omega)
              rw [hRestRev] at hIh
              exact hIh
        · by_cases hEq : fn0 = sn0
          · subst hEq
            have hEvenSum : ((2 ^ (b' + 1) + fn0) % 2 == 0) = true := by
              simp only [beq_iff_eq]; omega
            have hEven0 : (fn0 % 2 == 0) = true := by
              simp only [beq_iff_eq]; omega
            obtain ⟨t, htLt, hShiftSum, hShift0, hDivLt⟩ :=
              shiftWhileEven_add_two_pow (b' + 1) fn0 hSnPos hLt
            have hBtPos : 0 < b' + 1 - t := by omega
            obtain ⟨d, hdEq⟩ : ∃ d, b' + 1 - t = d + 1 := ⟨b' - t, by omega⟩
            have hPosD : 0 < 2 ^ d := pow2_pos d
            have hPowD : 2 ^ (d + 1) = 2 * 2 ^ d := pow2_succ_eq d
            have hDivSum :
                (2 ^ (b' + 1 - t) + fn0 / 2 ^ t) / 2 = 2 ^ d + (fn0 / 2 ^ t) / 2 := by
              rw [hdEq, add_pow2_div2]
            have hLhs :
                verifyConsistencyStep H (2 ^ (b' + 1) + fn0) (2 ^ (b' + 1) + fn0) fr sr
                    (s :: rest) =
                  verifyConsistencyStep H (2 ^ d + (fn0 / 2 ^ t) / 2) (2 ^ d + (fn0 / 2 ^ t) / 2)
                    (H.node s fr) (H.node s sr) rest := by
              conv => lhs; unfold verifyConsistencyStep
              simp only [hSnNe, beq_self_eq_true, Bool.or_true, hEvenSum,
                Bool.false_eq_true, ↓reduceIte]
              rw [hShiftSum]
              simp only [hDivSum]
            cases rest with
            | nil =>
                rw [hLhs]
                have hNe1 : (2 ^ d + (fn0 / 2 ^ t) / 2 == 0) = false :=
                  beq_false_of_ne (Nat.ne_of_gt (Nat.add_pos_left hPosD _))
                simp [verifyConsistencyStep, hNe1, hSn0Ne]
            | cons s2 rest2 =>
                obtain ⟨sib, revTail, hRestRev, hRevEq, hTailRev⟩ :=
                  reverse_cons_of_ne_nil s (s2 :: rest2) (by simp)
                rw [hLhs, hRevEq]; dsimp only; rw [hTailRev]
                have hRhs :
                    verifyConsistencyStep H fn0 fn0 fr sr (s :: revTail.reverse) =
                      verifyConsistencyStep H ((fn0 / 2 ^ t) / 2) ((fn0 / 2 ^ t) / 2)
                        (H.node s fr) (H.node s sr) revTail.reverse := by
                  conv => lhs; unfold verifyConsistencyStep
                  simp only [hSn0Ne, beq_self_eq_true, Bool.or_true, hEven0,
                    Bool.false_eq_true, ↓reduceIte]
                  rw [hShift0]
                rw [hRhs]
                have hDivLt2 : (fn0 / 2 ^ t) / 2 < 2 ^ d := by
                  rw [hdEq, hPowD] at hDivLt
                  omega
                have hIh := ih d ((fn0 / 2 ^ t) / 2) ((fn0 / 2 ^ t) / 2)
                  (H.node s fr) (H.node s sr) (by omega) hDivLt2
                rw [hRestRev] at hIh
                exact hIh
          · have hMod0 : (fn0 % 2 == 1) = false := beq_false_of_ne hOdd
            have hEqFalse : (fn0 == sn0) = false := beq_false_of_ne hEq
            have hLhs :
                verifyConsistencyStep H (2 ^ (b' + 1) + fn0) (2 ^ (b' + 1) + sn0) fr sr
                    (s :: rest) =
                  verifyConsistencyStep H (2 ^ b' + fn0 / 2) (2 ^ b' + sn0 / 2)
                    fr (H.node sr s) rest := by
              conv => lhs; unfold verifyConsistencyStep
              simp only [hSnNe, hModEq, hEqEq, hMod0, hEqFalse, Bool.or_self,
                Bool.false_eq_true, ↓reduceIte, add_pow2_div2]
            cases rest with
            | nil =>
                rw [hLhs]
                have hNe1 : (2 ^ b' + sn0 / 2 == 0) = false := beq_false_of_ne (by omega)
                simp [verifyConsistencyStep, hNe1, hSn0Ne]
            | cons s2 rest2 =>
                obtain ⟨sib, revTail, hRestRev, hRevEq, hTailRev⟩ :=
                  reverse_cons_of_ne_nil s (s2 :: rest2) (by simp)
                rw [hLhs, hRevEq]; dsimp only; rw [hTailRev]
                have hRhs :
                    verifyConsistencyStep H fn0 sn0 fr sr (s :: revTail.reverse) =
                      verifyConsistencyStep H (fn0 / 2) (sn0 / 2)
                        fr (H.node sr s) revTail.reverse := by
                  conv => lhs; unfold verifyConsistencyStep
                  simp only [hSn0Ne, hMod0, hEqFalse, Bool.or_self,
                    Bool.false_eq_true, ↓reduceIte]
                rw [hRhs]
                have hIh := ih b' (fn0 / 2) (sn0 / 2) fr (H.node sr s) (by omega) (by omega)
                rw [hRestRev] at hIh
                exact hIh

private theorem shiftTrailingOnes_of_even {fn sn : Nat} (hEven : fn % 2 = 0) :
    shiftTrailingOnes fn sn = (fn, sn) := by
  unfold shiftTrailingOnes
  have hNot : ¬ (fn % 2 = 1) := by omega
  simp [hNot]

private theorem shiftTrailingOnes_pow2_sub_one_self (b : Nat) :
    shiftTrailingOnes (2 ^ b - 1) (2 ^ b - 1) = (0, 0) := by
  induction b with
  | zero =>
      unfold shiftTrailingOnes
      simp
  | succ b ih =>
      have hPow : 2 ^ (b + 1) = 2 * 2 ^ b := pow2_succ_eq b
      have hPos : 0 < 2 ^ b := pow2_pos b
      have hOdd : (2 ^ (b + 1) - 1) % 2 = 1 := by omega
      have hDiv : (2 ^ (b + 1) - 1) / 2 = 2 ^ b - 1 := pow2_sub_one_div2 b
      unfold shiftTrailingOnes
      simp only [hOdd, ↓reduceDIte, hDiv]
      exact ih

private theorem shiftTrailingOnes_pow2_sub_one_hi (b sn : Nat)
    (hLo : 2 ^ b ≤ sn) (hHi : sn < 2 ^ (b + 1)) :
    shiftTrailingOnes (2 ^ b - 1) sn = (0, 1) := by
  induction b generalizing sn with
  | zero =>
      have hSn1 : sn = 1 := by
        have : 2 ^ 0 = 1 := rfl
        have : 2 ^ 1 = 2 := rfl
        omega
      subst hSn1
      unfold shiftTrailingOnes
      simp
  | succ b ih =>
      have hPow : 2 ^ (b + 1) = 2 * 2 ^ b := pow2_succ_eq b
      have hPow2 : 2 ^ (b + 2) = 2 * 2 ^ (b + 1) := pow2_succ_eq (b + 1)
      have hPos : 0 < 2 ^ b := pow2_pos b
      have hOdd : (2 ^ (b + 1) - 1) % 2 = 1 := by omega
      have hDiv : (2 ^ (b + 1) - 1) / 2 = 2 ^ b - 1 := pow2_sub_one_div2 b
      unfold shiftTrailingOnes
      simp only [hOdd, ↓reduceDIte, hDiv]
      exact ih (sn / 2) (by omega) (by omega)

private theorem shiftTrailingOnes_left_split (b x sn : Nat)
    (hxLt : x < 2 ^ b - 1) (hLo : 2 ^ b ≤ sn) (hHi : sn < 2 ^ (b + 1)) :
    ∃ r < b,
      shiftTrailingOnes x sn = (x / 2 ^ r, sn / 2 ^ r) ∧
      shiftTrailingOnes x (2 ^ b - 1) = (x / 2 ^ r, 2 ^ (b - r) - 1) ∧
      x / 2 ^ r < 2 ^ (b - r) ∧
      2 ^ (b - r) ≤ sn / 2 ^ r ∧
      sn / 2 ^ r < 2 ^ (b - r + 1) := by
  induction b generalizing x sn with
  | zero =>
      have : 2 ^ 0 = 1 := rfl
      omega
  | succ b ih =>
      have hPow : 2 ^ (b + 1) = 2 * 2 ^ b := pow2_succ_eq b
      have hPow2 : 2 ^ (b + 2) = 2 * 2 ^ (b + 1) := pow2_succ_eq (b + 1)
      have hPos : 0 < 2 ^ b := pow2_pos b
      by_cases hEven : x % 2 = 0
      · refine ⟨0, by omega, ?_, ?_, ?_, ?_, ?_⟩
        · simpa using shiftTrailingOnes_of_even (sn := sn) hEven
        · simpa using shiftTrailingOnes_of_even (sn := 2 ^ (b + 1) - 1) hEven
        · simpa using (by omega : x < 2 ^ (b + 1))
        · simpa using hLo
        · simpa using hHi
      · have hOdd : x % 2 = 1 := by omega
        have hStepSn : shiftTrailingOnes x sn = shiftTrailingOnes (x / 2) (sn / 2) := by
          conv => lhs; unfold shiftTrailingOnes
          simp only [hOdd, ↓reduceDIte]
        have hStepBound :
            shiftTrailingOnes x (2 ^ (b + 1) - 1) =
              shiftTrailingOnes (x / 2) (2 ^ b - 1) := by
          conv => lhs; unfold shiftTrailingOnes
          simp only [hOdd, ↓reduceDIte, pow2_sub_one_div2]
        obtain ⟨r, hrLt, hEqSn, hEqBound, hxDivLt, hSnDivLo, hSnDivHi⟩ :=
          ih (x / 2) (sn / 2) (by omega) (by omega) (by omega)
        have hSub : b + 1 - (r + 1) = b - r := by omega
        have hDivX : x / 2 ^ (r + 1) = x / 2 / 2 ^ r := by
          rw [pow2_succ_eq, Nat.div_div_eq_div_mul]
        have hDivSn : sn / 2 ^ (r + 1) = sn / 2 / 2 ^ r := by
          rw [pow2_succ_eq, Nat.div_div_eq_div_mul]
        refine ⟨r + 1, by omega, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hStepSn, hEqSn, hDivX, hDivSn]
        · rw [hStepBound, hEqBound, hSub, hDivX]
        · rw [hSub, hDivX]; exact hxDivLt
        · rw [hSub, hDivSn]; exact hSnDivLo
        · rw [hSub, hDivSn]; exact hSnDivHi

private theorem shiftTrailingOnes_right_split (b x y : Nat)
    (hxLt : x < 2 ^ b - 1) (hLe : x ≤ y) (hyLt : y < 2 ^ b) :
    ∃ r < b,
      shiftTrailingOnes (2 ^ b + x) (2 ^ b + y) =
        (2 ^ (b - r) + x / 2 ^ r, 2 ^ (b - r) + y / 2 ^ r) ∧
      shiftTrailingOnes x y = (x / 2 ^ r, y / 2 ^ r) ∧
      x / 2 ^ r ≤ y / 2 ^ r ∧
      y / 2 ^ r < 2 ^ (b - r) := by
  induction b generalizing x y with
  | zero =>
      have : 2 ^ 0 = 1 := rfl
      omega
  | succ b ih =>
      have hPow : 2 ^ (b + 1) = 2 * 2 ^ b := pow2_succ_eq b
      have hPos : 0 < 2 ^ b := pow2_pos b
      by_cases hEven : x % 2 = 0
      · have hEvenSum : (2 ^ (b + 1) + x) % 2 = 0 := by omega
        refine ⟨0, by omega, ?_, ?_, ?_, ?_⟩
        · simpa using shiftTrailingOnes_of_even (sn := 2 ^ (b + 1) + y) hEvenSum
        · simpa using shiftTrailingOnes_of_even (sn := y) hEven
        · simpa using hLe
        · simpa using hyLt
      · have hOdd : x % 2 = 1 := by omega
        have hOddSum : (2 ^ (b + 1) + x) % 2 = 1 := by omega
        have hStepSum :
            shiftTrailingOnes (2 ^ (b + 1) + x) (2 ^ (b + 1) + y) =
              shiftTrailingOnes (2 ^ b + x / 2) (2 ^ b + y / 2) := by
          conv => lhs; unfold shiftTrailingOnes
          simp only [hOddSum, ↓reduceDIte, add_pow2_div2]
        have hStep0 : shiftTrailingOnes x y = shiftTrailingOnes (x / 2) (y / 2) := by
          conv => lhs; unfold shiftTrailingOnes
          simp only [hOdd, ↓reduceDIte]
        obtain ⟨r, hrLt, hEqSum, hEq0, hDivLe, hDivLt⟩ :=
          ih (x / 2) (y / 2) (by omega) (by omega) (by omega)
        have hSub : b + 1 - (r + 1) = b - r := by omega
        have hDivX : x / 2 ^ (r + 1) = x / 2 / 2 ^ r := by
          rw [pow2_succ_eq, Nat.div_div_eq_div_mul]
        have hDivY : y / 2 ^ (r + 1) = y / 2 / 2 ^ r := by
          rw [pow2_succ_eq, Nat.div_div_eq_div_mul]
        refine ⟨r + 1, by omega, ?_, ?_, ?_, ?_⟩
        · rw [hStepSum, hEqSum, hSub, hDivX, hDivY]
        · rw [hStep0, hEq0, hDivX, hDivY]
        · rw [hDivX, hDivY]; exact hDivLe
        · rw [hSub, hDivY]; exact hDivLt

private theorem evalConsistencyRev_eq_verifyConsistencyStep {D : Type} (H : HashAlg D)
    (m n : Nat) (seed : D) (whole : Bool) (proof : List D)
    (hmPos : 0 < m) (hmLe : m ≤ n) (hValid : m < n ∨ IsPow2 m) :
    evalConsistencyRev H m n seed whole proof.reverse =
      if whole && isPow2Bool m then
        verifyConsistencyStep H (shiftTrailingOnes (m - 1) (n - 1)).1
          (shiftTrailingOnes (m - 1) (n - 1)).2 seed seed proof
      else
        match proof with
        | [] => none
        | first :: rest =>
            verifyConsistencyStep H (shiftTrailingOnes (m - 1) (n - 1)).1
              (shiftTrailingOnes (m - 1) (n - 1)).2 first first rest := by
  by_cases hEq : m = n
  · subst hEq
    have hPow : IsPow2 m := by
      rcases hValid with hLt | hP
      · omega
      · exact hP
    rcases hPow with ⟨b, rfl⟩
    have hShift : shiftTrailingOnes (2 ^ b - 1) (2 ^ b - 1) = (0, 0) :=
      shiftTrailingOnes_pow2_sub_one_self b
    have hPowBool : isPow2Bool (2 ^ b) = true := (isPow2Bool_eq_true_iff (2 ^ b)).mpr ⟨b, rfl⟩
    rw [hShift, hPowBool]
    cases whole with
    | true =>
        simp only [Bool.and_self, ↓reduceIte]
        cases proof with
        | nil =>
            conv => lhs; unfold evalConsistencyRev
            simp [verifyConsistencyStep]
        | cons s rest =>
            conv => lhs; unfold evalConsistencyRev
            simp [verifyConsistencyStep]
    | false =>
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        cases proof with
        | nil =>
            conv => lhs; unfold evalConsistencyRev
            simp
        | cons first rest =>
            cases rest with
            | nil =>
                conv => lhs; unfold evalConsistencyRev
                simp [verifyConsistencyStep]
            | cons s2 rest2 =>
                obtain ⟨sib, revTail, _, hRevEq, _⟩ :=
                  reverse_cons_of_ne_nil first (s2 :: rest2) (by simp)
                conv => lhs; unfold evalConsistencyRev
                rw [hRevEq]
                cases revTail with
                | nil => simp [verifyConsistencyStep]
                | cons _ _ => simp [verifyConsistencyStep]
  · have hmLt : m < n := by omega
    have hGe2 : 2 ≤ n := by omega
    have hNotBad : ¬ (n ≤ 1 ∨ m = 0 ∨ n < m) := by omega
    obtain ⟨hkPos, hkLt, hkGe, ⟨b, hkEq⟩⟩ := splitPoint_spec hGe2
    have hPow2 : 2 ^ (b + 1) = 2 * 2 ^ b := pow2_succ_eq b
    by_cases hLeft : m ≤ splitPoint n
    · by_cases hmEqK : m = splitPoint n
      · have hShift : shiftTrailingOnes (m - 1) (n - 1) = (0, 1) := by
          rw [hmEqK, hkEq]
          exact shiftTrailingOnes_pow2_sub_one_hi b (n - 1) (by rw [← hkEq]; omega)
            (by rw [hPow2, ← hkEq]; omega)
        have hPowM : IsPow2 m := by rw [hmEqK, hkEq]; exact ⟨b, rfl⟩
        have hPowBool : isPow2Bool m = true := (isPow2Bool_eq_true_iff m).mpr hPowM
        have hShiftRec : shiftTrailingOnes (m - 1) (splitPoint n - 1) = (0, 0) := by
          rw [hmEqK, hkEq]
          exact shiftTrailingOnes_pow2_sub_one_self b
        rw [hShift, hPowBool]
        dsimp only
        cases whole with
        | true =>
            simp only [Bool.and_self, ↓reduceIte]
            rw [verifyConsistencyStep_left_split H proof 0 0 1 seed seed
              (by decide) (by decide) (by decide)]
            conv => lhs; unfold evalConsistencyRev
            simp only [hEq, hNotBad, ↓reduceIte, hLeft]
            cases hRev : proof.reverse with
            | nil => rfl
            | cons sib revRest =>
                dsimp only
                have ih := evalConsistencyRev_eq_verifyConsistencyStep H m (splitPoint n)
                  seed true revRest.reverse hmPos hLeft (Or.inr hPowM)
                rw [List.reverse_reverse, hShiftRec, hPowBool] at ih
                simp only [Bool.and_self, ↓reduceIte] at ih
                rw [ih]
        | false =>
            simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            cases proof with
            | nil =>
                conv => lhs; unfold evalConsistencyRev
                simp [hEq, hNotBad]
            | cons first rest =>
                cases rest with
                | nil =>
                    conv => lhs; unfold evalConsistencyRev
                    simp only [hEq, hNotBad, ↓reduceIte, hLeft, List.reverse_cons,
                      List.reverse_nil, List.nil_append]
                    conv => lhs; arg 2; unfold evalConsistencyRev
                    simp [hmEqK, verifyConsistencyStep]
                | cons s2 rest2 =>
                    obtain ⟨sib, revTail, hRestRev, hRevEq, hTailRev⟩ :=
                      reverse_cons_of_ne_nil first (s2 :: rest2) (by simp)
                    dsimp only
                    rw [verifyConsistencyStep_left_split H (s2 :: rest2) 0 0 1 first first
                      (by decide) (by decide) (by decide), hRestRev]
                    dsimp only
                    conv => lhs; unfold evalConsistencyRev
                    simp only [hEq, hNotBad, ↓reduceIte, hLeft, hRevEq]
                    have ih := evalConsistencyRev_eq_verifyConsistencyStep H m (splitPoint n)
                      seed false (first :: revTail.reverse) hmPos hLeft (Or.inr hPowM)
                    rw [← hTailRev, List.reverse_reverse, hShiftRec] at ih
                    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at ih
                    rw [ih, hTailRev]
      · have hmLtK : m < splitPoint n := by omega
        obtain ⟨r, hrLt, hShiftSn, hShiftBound, hxDivLt, hSnDivLo, hSnDivHi⟩ :=
          shiftTrailingOnes_left_split b (m - 1) (n - 1)
            (by rw [← hkEq]; omega)
            (by rw [← hkEq]; omega)
            (by rw [hPow2, ← hkEq]; omega)
        have hShiftRec :
            shiftTrailingOnes (m - 1) (splitPoint n - 1) =
              ((m - 1) / 2 ^ r, 2 ^ (b - r) - 1) := by
          rw [hkEq]; exact hShiftBound
        rw [hShiftSn]
        dsimp only
        cases hCond : (whole && isPow2Bool m) with
        | true =>
            simp only [↓reduceIte]
            rw [verifyConsistencyStep_left_split H proof (b - r)
              ((m - 1) / 2 ^ r) ((n - 1) / 2 ^ r) seed seed hxDivLt hSnDivLo hSnDivHi]
            conv => lhs; unfold evalConsistencyRev
            simp only [hEq, hNotBad, ↓reduceIte, hLeft]
            cases hRev : proof.reverse with
            | nil => rfl
            | cons sib revRest =>
                dsimp only
                have ih := evalConsistencyRev_eq_verifyConsistencyStep H m (splitPoint n)
                  seed whole revRest.reverse hmPos hLeft (Or.inl hmLtK)
                rw [List.reverse_reverse, hShiftRec, hCond] at ih
                simp only [↓reduceIte] at ih
                rw [ih]
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases proof with
            | nil =>
                conv => lhs; unfold evalConsistencyRev
                simp [hEq, hNotBad]
            | cons first rest =>
                cases rest with
                | nil =>
                    have hSnPos : 0 < (n - 1) / 2 ^ r := by
                      have := pow2_pos (b - r); omega
                    have hSnNe : ((n - 1) / 2 ^ r == 0) = false := beq_false_of_ne (by omega)
                    conv => lhs; unfold evalConsistencyRev
                    simp only [hEq, hNotBad, ↓reduceIte, hLeft, List.reverse_cons,
                      List.reverse_nil, List.nil_append]
                    have hNeK : m ≠ splitPoint n := by omega
                    have hNotBadK : ¬ (splitPoint n ≤ 1 ∨ m = 0 ∨ splitPoint n < m) := by omega
                    conv => lhs; arg 2; unfold evalConsistencyRev
                    simp [hNeK, hNotBadK, verifyConsistencyStep, hSnNe]
                | cons s2 rest2 =>
                    obtain ⟨sib, revTail, hRestRev, hRevEq, hTailRev⟩ :=
                      reverse_cons_of_ne_nil first (s2 :: rest2) (by simp)
                    dsimp only
                    rw [verifyConsistencyStep_left_split H (s2 :: rest2) (b - r)
                      ((m - 1) / 2 ^ r) ((n - 1) / 2 ^ r) first first
                      hxDivLt hSnDivLo hSnDivHi, hRestRev]
                    dsimp only
                    conv => lhs; unfold evalConsistencyRev
                    simp only [hEq, hNotBad, ↓reduceIte, hLeft, hRevEq]
                    have ih := evalConsistencyRev_eq_verifyConsistencyStep H m (splitPoint n)
                      seed whole (first :: revTail.reverse) hmPos hLeft (Or.inl hmLtK)
                    rw [← hTailRev, List.reverse_reverse, hShiftRec, hCond] at ih
                    simp only [Bool.false_eq_true, ↓reduceIte] at ih
                    rw [ih, hTailRev]
    · have hmGtK : splitPoint n < m := by omega
      have hNotPowM : ¬ IsPow2 m :=
        not_isPow2_between (b := b) (by rw [← hkEq]; omega) (by rw [hPow2, ← hkEq]; omega)
      have hPowFalse : isPow2Bool m = false := by
        cases hB : isPow2Bool m with
        | false => rfl
        | true => exact absurd ((isPow2Bool_eq_true_iff m).mp hB) hNotPowM
      have hmSubEq : m - 1 = 2 ^ b + (m - splitPoint n - 1) := by rw [← hkEq]; omega
      have hnSubEq : n - 1 = 2 ^ b + (n - splitPoint n - 1) := by rw [← hkEq]; omega
      obtain ⟨r, hrLt, hShiftSum, hShift0, hDivLe, hDivLt⟩ :=
        shiftTrailingOnes_right_split b (m - splitPoint n - 1) (n - splitPoint n - 1)
          (by rw [← hkEq]; omega) (by omega) (by rw [← hkEq]; omega)
      rw [← hmSubEq, ← hnSubEq] at hShiftSum
      rw [hShiftSum, hPowFalse]
      dsimp only
      simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      cases proof with
      | nil =>
          conv => lhs; unfold evalConsistencyRev
          simp [hEq, hNotBad]
      | cons first rest =>
          cases rest with
          | nil =>
              have hPosD : 0 < 2 ^ (b - r) := pow2_pos (b - r)
              have hSnNe : (2 ^ (b - r) + (n - splitPoint n - 1) / 2 ^ r == 0) = false :=
                beq_false_of_ne (Nat.ne_of_gt (Nat.add_pos_left hPosD _))
              conv => lhs; unfold evalConsistencyRev
              simp only [hEq, hNotBad, ↓reduceIte, hLeft, List.reverse_cons,
                List.reverse_nil, List.nil_append]
              have hNeSub : m - splitPoint n ≠ n - splitPoint n := by omega
              conv => lhs; arg 2; unfold evalConsistencyRev
              simp [hNeSub, verifyConsistencyStep, hSnNe]
          | cons s2 rest2 =>
              obtain ⟨sib, revTail, hRestRev, hRevEq, hTailRev⟩ :=
                reverse_cons_of_ne_nil first (s2 :: rest2) (by simp)
              dsimp only
              rw [verifyConsistencyStep_right_split H (s2 :: rest2) (b - r)
                ((m - splitPoint n - 1) / 2 ^ r) ((n - splitPoint n - 1) / 2 ^ r)
                first first hDivLe hDivLt, hRestRev]
              dsimp only
              conv => lhs; unfold evalConsistencyRev
              simp only [hEq, hNotBad, ↓reduceIte, hLeft, hRevEq]
              have ih := evalConsistencyRev_eq_verifyConsistencyStep H
                (m - splitPoint n) (n - splitPoint n) seed false (first :: revTail.reverse)
                (by omega) (by omega) (Or.inl (by omega))
              rw [← hTailRev, List.reverse_reverse, hShift0] at ih
              simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at ih
              rw [ih, hTailRev]
termination_by n
decreasing_by all_goals omega

/-- Bit-level consistency equivalence: the executable RFC 9162 bit-twiddling
verifier `verifyConsistencyBits` accepts if and only if `m < n` and the
structural evaluator `evalConsistency` reconstructs `(earlierRoot, laterRoot)`. -/
theorem verifyConsistencyBits_iff_evalConsistency {D : Type} [BEq D] [LawfulBEq D]
    (H : HashAlg D) (m n : Nat) (earlierRoot laterRoot : D) (proof : List D) :
    verifyConsistencyBits H m n earlierRoot laterRoot proof = true ↔
      m < n ∧ evalConsistency H m n earlierRoot proof = some (earlierRoot, laterRoot) := by
  unfold verifyConsistencyBits evalConsistency
  by_cases hBad : m = 0 ∨ n ≤ m
  · rcases hBad with rfl | hGe
    · constructor
      · intro h; simp at h
      · rintro ⟨hLt, hEval⟩
        unfold evalConsistencyRev at hEval
        have hNe : (0 : Nat) ≠ n := by omega
        simp [hNe] at hEval
    · have hCond : (m == 0 || decide (m ≥ n)) = true := by
        have : decide (m ≥ n) = true := by simp [hGe]
        simp [this]
      rw [hCond]
      constructor
      · intro h; simp at h
      · rintro ⟨hLt, _⟩; omega
  · have hmPos : 0 < m := by omega
    have hmLt : m < n := by omega
    have hmNe : (m == 0) = false := beq_false_of_ne (by omega)
    have hGeFalse : decide (m ≥ n) = false := by
      simp only [decide_eq_false_iff_not]; omega
    simp only [hmNe, hGeFalse, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    have hBridge := evalConsistencyRev_eq_verifyConsistencyStep H m n earlierRoot true proof
      hmPos (by omega) (Or.inl hmLt)
    rw [hBridge]
    cases hPowBool : isPow2Bool m with
    | true =>
        simp only [Bool.true_and, ↓reduceIte, hmLt, true_and]
        cases verifyConsistencyStep H (shiftTrailingOnes (m - 1) (n - 1)).1
            (shiftTrailingOnes (m - 1) (n - 1)).2 earlierRoot earlierRoot proof with
        | none => simp
        | some p =>
            cases p with
            | mk fr sr =>
                simp [Bool.and_eq_true, Prod.mk.injEq]
    | false =>
        simp only [Bool.true_and, Bool.false_eq_true, ↓reduceIte, hmLt, true_and]
        cases proof with
        | nil => simp
        | cons first rest =>
            dsimp only
            cases verifyConsistencyStep H (shiftTrailingOnes (m - 1) (n - 1)).1
                (shiftTrailingOnes (m - 1) (n - 1)).2 first first rest with
            | none => simp
            | some p =>
                cases p with
                | mk fr sr =>
                    simp [Bool.and_eq_true, Prod.mk.injEq]

/-- Direct bit-level consistency completeness: `verifyConsistencyBits` accepts
every proof generated by `subproof` for `0 < m < xs.length`. -/
theorem verifyConsistencyBits_complete {D : Type} [BEq D] [LawfulBEq D]
    (H : HashAlg D) (xs : List D) (m : Nat)
    (hmPos : 0 < m) (hmLt : m < xs.length) :
    verifyConsistencyBits H m xs.length
      (merkleHash H (xs.take m)) (merkleHash H xs)
      (subproof H xs m true) = true :=
  (verifyConsistencyBits_iff_evalConsistency H m xs.length
    (merkleHash H (xs.take m)) (merkleHash H xs) (subproof H xs m true)).mpr
    ⟨hmLt, consistency_complete H xs m hmPos (by omega)⟩

/-- Direct bit-level end-to-end soundness to `Merci.Ledger.Protocol.Extends`:
given an injective leaf hash into a collision-free RFC 9162 hash algebra,
acceptance by the executable bit-twiddling verifier `verifyConsistencyBits`
implies `Protocol.Extends oldLog newLog`. -/
theorem verifyConsistencyBits_sound_extends {Id Payload D : Type} [BEq D] [LawfulBEq D]
    (H : HashAlg D)
    (leafHash : Merci.Ledger.Protocol.Entry Id Payload → D)
    (hCF : CollisionFree H (fun d => ∃ e, leafHash e = d))
    (hLeafInj : ∀ {e1 e2}, leafHash e1 = leafHash e2 → e1 = e2)
    (oldLog newLog : Merci.Ledger.Protocol.Log Id Payload)
    (proof : List D)
    (hVer : verifyConsistencyBits H oldLog.length newLog.length
      (merkleHash H (oldLog.map leafHash)) (merkleHash H (newLog.map leafHash))
      proof = true) :
    Merci.Ledger.Protocol.Extends oldLog newLog := by
  have ⟨hLt, hEval⟩ :=
    (verifyConsistencyBits_iff_evalConsistency H oldLog.length newLog.length
      (merkleHash H (oldLog.map leafHash)) (merkleHash H (newLog.map leafHash))
      proof).mp hVer
  have hPos : 0 < oldLog.length := by
    by_cases h0 : oldLog.length = 0
    · unfold evalConsistency evalConsistencyRev at hEval
      have hNe : (0 : Nat) ≠ newLog.length := by omega
      simp [h0, hNe] at hEval
    · omega
  exact ledger_consistency_implies_extends H leafHash hCF hLeafInj
    oldLog newLog hPos (by omega) proof hEval

end Merci.Ledger.Merkle
