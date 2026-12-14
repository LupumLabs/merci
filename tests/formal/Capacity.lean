import Residual

/-!
# How many states does a coordinated-edit checker need?

The original and candidate bytes are fixed. Every map is a bijection of two
disjoint name lists. All the closed-context observations coincide. Nevertheless
a deterministic summary answering one-reference clients on the first k
source names at one common finite budget needs exactly n! / (n-k)! states.
The state is the only information passed between storage and query.
-/
namespace Merci.Correspondence.Capacity
open List Bounded

/-- Number of possible images of k distinct source names among n targets. -/
def falling (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => n * falling (n-1) k

private def selections (xs : List String) : Nat → List (List String)
  | 0 => [[]]
  | k+1 => xs.flatMap fun x => (selections (xs.erase x) k).map (x :: ·)

private theorem selection_count (xs : List String) (k : Nat) :
    (selections xs k).length = falling xs.length k := by
  induction k generalizing xs with
  | zero => rfl
  | succ k ih =>
    rw [selections, length_flatMap]
    have len : xs.map (fun x => ((selections (xs.erase x) k).map (x :: ·)).length) =
        xs.map (fun _ => falling (xs.length - 1) k) := by
      apply map_congr_left
      intro x hx
      rw [length_map, ih, length_erase_of_mem hx]
    rw [len, map_const', sum_replicate_nat, falling]

private theorem selection_nodup (xs : List String) (nd : xs.Nodup) (k : Nat) :
    (selections xs k).Nodup := by
  induction k generalizing xs with
  | zero => simp [selections]
  | succ k ih =>
    rw [selections, Nodup, pairwise_flatMap]
    constructor
    · intro x _
      rw [pairwise_map]
      exact Pairwise.imp (fun ne e => ne (cons.inj e).2) (ih _ (nd.erase x))
    · refine Pairwise.imp ?_ nd
      intro a b ne u hu v hv eq
      obtain ⟨_, _, rfl⟩ := mem_map.mp hu
      obtain ⟨_, _, rfl⟩ := mem_map.mp hv
      exact ne (cons.inj eq).1

private theorem selection_iff {xs ys : List String} {k : Nat} (le : k ≤ xs.length) :
    ys ∈ selections xs k ↔ ∃ zs : List String, zs.Perm xs ∧ zs.take k = ys := by
  induction k generalizing xs ys with
  | zero =>
    simp only [selections, mem_singleton, take_zero]
    exact ⟨fun h => ⟨xs, .refl _, h.symm⟩, fun ⟨_, _, h⟩ => h.symm⟩
  | succ k ih =>
    rw [selections, mem_flatMap]
    constructor
    · rintro ⟨x, hx, rest⟩
      obtain ⟨tail, ht, rfl⟩ := mem_map.mp rest
      obtain ⟨zs, perm, rfl⟩ := (ih (by rw [length_erase_of_mem hx]; omega)).mp ht
      exact ⟨x :: zs, (Perm.cons x perm).trans (perm_cons_erase hx).symm, rfl⟩
    · rintro ⟨_ | ⟨x, zs⟩, perm, rfl⟩
      · have := perm.length_eq
        simp at this
        omega
      · have hx := perm.mem_iff.mp mem_cons_self
        have rest : zs.Perm (xs.erase x) := by simpa using perm.erase x
        refine ⟨x, hx, mem_map.mpr ⟨zs.take k, ?_, rfl⟩⟩
        exact (ih (by rw [length_erase_of_mem hx]; omega)).mpr ⟨zs, rest, rfl⟩

/-- Lists and the fresh reader are fixed before any map or budget is chosen. -/
structure Family where
  src : List String
  tgt : List String
  z : String
  length_eq : src.length = tgt.length
  pos : src ≠ []
  left : src.Nodup
  right : tgt.Nodup
  left_ok : "" ∉ src
  right_ok : "" ∉ tgt
  disjoint : src.Disjoint tgt
  nz : z ≠ ""
  zs : z ∉ src
  zt : z ∉ tgt

private def emptyValue (s : String) : Declaration := ⟨s, [.value ""]⟩
private def data (xs : List String) : Artifact := xs.map emptyValue

@[simp] private theorem labels (xs : List String) : names (data xs) = xs := by
  simp [data, emptyValue, names, Function.comp_def]

private theorem formed {xs : List String} (pos : xs ≠ []) (nd : xs.Nodup)
    (good : "" ∉ xs) : wellFormed (data xs) := by
  simp only [wellFormed, Bool.and_eq_true, Bool.not_eq_true', all_eq_true, labels, decide_eq_true_eq]
  refine ⟨⟨?_, ?_⟩, nd⟩
  · cases xs <;> simp_all [data]
  · intro d hd
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hd
    exact ⟨String.isEmpty_eq_false_iff.mpr fun eq => good (eq ▸ ha), rfl⟩

namespace Family
variable (b : Family)
abbrev Order := {xs : List String // xs.Perm b.tgt}
def entries (v : b.Order) := (b.src.zip v.val).map (fun (a,c) => Rename.mk a c)

private theorem sources (v : b.Order) : (b.entries v).map Rename.source = b.src := by
  rw [entries, map_map]
  exact map_fst_zip (by rw [b.length_eq, v.property.length_eq]; exact Nat.le_refl _)

private theorem targets (v : b.Order) : (b.entries v).map Rename.target = v.val := by
  rw [entries, map_map]
  exact map_snd_zip (by rw [b.length_eq, v.property.length_eq]; exact Nat.le_refl _)

private theorem nd (v : b.Order) : ((b.entries v).map Rename.source).Nodup :=
  (b.sources v).symm ▸ b.left

private theorem at_name (v : b.Order) (x : String) (hx : x ∈ b.src) :
    ∃ y ∈ b.tgt, lookup (b.entries v) x = some y := by
  rw [← b.sources v] at hx
  obtain ⟨e, he, rfl⟩ := mem_map.mp hx
  refine ⟨e.target, v.property.mem_iff.mp ?_, lookup_of_mem (b.nd v) he⟩
  rw [← b.targets v]
  exact mem_map_of_mem he

private theorem recover (v : b.Order) :
    b.src.map (denote (b.entries v)) = v.val := by
  calc
    _ = ((b.entries v).map Rename.source).map (denote (b.entries v)) := by rw [b.sources]
    _ = (b.entries v).map Rename.target := by
      rw [map_map]
      exact map_congr_left fun e he => by simp [denote, lookup_of_mem (b.nd v) he]
    _ = _ := b.targets v

/-- Each map changes only how the two fixed artifacts are aligned. -/
def message (v : b.Order) : Piece where
  src := data b.src
  tgt := data b.tgt
  ren := b.entries v
  ok := by
    have len : b.src.length = (b.entries v).length := by
      simpa using congrArg List.length (b.sources v).symm
    have rightPos : b.tgt ≠ [] := length_pos_iff.mp (b.length_eq ▸ length_pos_iff.mpr b.pos)
    have tf := formed rightPos b.right b.right_ok
    have namesNodup : (names (data b.tgt)).Nodup := by rw [labels]; exact b.right
    simp only [audit, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, all_eq_true,
      Bool.not_eq_true', labels, b.sources, b.targets]
    refine ⟨⟨⟨⟨⟨⟨⟨formed b.pos b.left b.left_ok, tf⟩, ?_⟩, ?_⟩, ?_⟩, b.left⟩,
      v.property.nodup_iff.mpr b.right⟩, ?_⟩
    · simpa [data] using b.length_eq
    · simpa [data] using len
    · intro e he
      have hs : e.source ∈ b.src := by rw [← b.sources v]; exact mem_map_of_mem he
      have ht : e.target ∈ b.tgt := v.property.mem_iff.mp (by
        rw [← b.targets v]; exact mem_map_of_mem he)
      exact ⟨⟨⟨String.isEmpty_eq_false_iff.mpr (fun eq => b.left_ok (eq ▸ hs)),
        String.isEmpty_eq_false_iff.mpr (fun eq => b.right_ok (eq ▸ ht))⟩, hs⟩, ht⟩
    · rw [bodiesCorrespond, all_eq_true]
      intro d hd
      obtain ⟨x, hx, rfl⟩ := mem_map.mp hd
      obtain ⟨y, hy, lookupY⟩ := b.at_name v x hx
      have found : Merci.Correspondence.find (data b.tgt) y = some (emptyValue y) :=
        find_of_mem namesNodup (mem_map_of_mem hy)
      simp [emptyValue, lookupY, found, corresponds]

private theorem dest (v : b.Order) {x : String} (hx : x ∈ b.src) :
    denote (b.entries v) x ∈ b.tgt := by
  obtain ⟨y, hy, h⟩ := b.at_name v x hx
  simpa only [denote, h, Option.getD_some] using hy

private theorem moves (v : b.Order) (x : String) :
    (b.message v).moved x ↔ x ∈ b.src ∨ x ∈ b.tgt := by
  have no : ¬(b.message v).fixed x := by
    rintro ⟨hx, he⟩
    change x ∈ names (data b.src) at hx
    rw [labels] at hx
    change denote (b.entries v) x = x at he
    exact disjoint_left.mp b.disjoint hx (he ▸ b.dest v hx)
  simp only [Piece.moved, no, not_false_eq_true, and_true]
  simp only [Piece.defines, Piece.exportsName, message, labels]

/-- Every separately passing context, at every budget, sees the same result. -/
theorem closed (v w : b.Order) (c : Piece) (l : Limits) :
    Bounded.observe (b.message v) c l = Bounded.observe (b.message w) c l := by
  apply Bounded.sufficient
  apply (reduced_iff ..).mp
  exact ⟨⟨fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl,
      fun x => (b.moves v x).trans (b.moves w x).symm⟩, rfl, rfl, rfl⟩

private def mass (xs : List String) := (xs.map String.utf8ByteSize).sum

private theorem small {xs : List String} {x : String} (hx : x ∈ xs) :
    x.utf8ByteSize ≤ mass xs := by
  induction xs with
  | nil => simp at hx
  | cons s ss ih =>
    change x.utf8ByteSize ≤ s.utf8ByteSize + mass ss
    rcases mem_cons.mp hx with rfl | h
    · omega
    · exact Nat.le_trans (ih h) (Nat.le_add_left ..)

/-- The budget is chosen before the permutation or query. -/
def budget : Limits :=
  ⟨b.src.length + 1, b.src.length + 1, 2 * (mass b.src + mass b.tgt + b.z.utf8ByteSize)⟩

theorem positive : Bounded.Positive b.budget := by
  have hn : b.z.utf8ByteSize ≠ 0 := fun eq => b.nz (String.utf8ByteSize_eq_zero_iff.mp eq)
  simp only [Positive, budget]
  omega

private theorem count (xs : List String) (z r : String) :
    (data xs ++ Residual.readName z r).length = xs.length + 1 ∧
    atoms (data xs ++ Residual.readName z r) = xs.length + 1 ∧
    bytes (data xs ++ Residual.readName z r) = mass xs + (z.utf8ByteSize + r.utf8ByteSize) := by
  simp [data, emptyValue, Residual.readName, mass, atoms, bytes, atomBytes,
    Function.comp_def, map_const', sum_replicate_nat, sum_append]

/-- The boolean query oracle for one fixed budget returns exactly one
specified matrix entry, even when that client would fail alone. -/
theorem answer (v : b.Order) {x y : String} (hx : x ∈ b.src) (hy : y ∈ b.tgt) :
    Residual.Costs.observe (b.message v) (Residual.readName b.z x)
      (Residual.readName b.z y) [⟨b.z,b.z⟩] b.budget = true ↔ denote (b.entries v) x = y := by
  have plain := Residual.reader_iff (b.message v) (x := x) (y := y) b.nz
    (by simp only [Piece.defines, message, labels]; exact b.zs)
    (by simp only [Piece.exportsName, message, labels]; exact b.zt)
    (by simp only [Piece.defines, message, labels]; exact hx)
  simp only [Residual.Costs.observe, boundedAudit, Bool.and_eq_true, decide_eq_true_eq]
  unfold Residual.append at plain
  rw [plain]
  refine and_iff_left ?_
  have mapLen : (b.entries v).length = b.src.length := by
    simpa using congrArg List.length (b.sources v)
  have mcost : mapBytes (b.entries v) = mass b.src + mass b.tgt := by
    simpa only [message, labels, mass] using map_bytes_eq (b.message v)
  have app : mapBytes (b.entries v ++ [⟨b.z,b.z⟩]) =
      mapBytes (b.entries v) + (b.z.utf8ByteSize + b.z.utf8ByteSize) := by
    simp [mapBytes, sum_append]
  obtain ⟨sl, sa, sb⟩ := count b.src b.z x
  obtain ⟨tl, ta, tb⟩ := count b.tgt b.z y
  have xcost := small hx
  have ycost := small hy
  have len := b.length_eq
  simp only [message, budget, sl, tl, length_append, length_cons, length_nil, sa, ta, sb, tb, app]
  omega

/-- The caller names the first k source entries it may query before the
bijection is chosen. It sees only the stored state and a single pair. -/
def Exact (k : Nat) {State : Type} (save : Piece → State)
    (query : State → String → String → Bool) :=
  ∀ (v : b.Order) (x : String), x ∈ b.src.take k → ∀ y ∈ b.tgt,
    query (save (b.message v)) x y =
      Residual.Costs.observe (b.message v) (Residual.readName b.z x)
        (Residual.readName b.z y) [⟨b.z,b.z⟩] b.budget

variable {k : Nat} {State : Type} {save : Piece → State} {query : State → String → String → Bool}

theorem separates (ok : b.Exact k save query) {v w : b.Order}
    (eq : save (b.message v) = save (b.message w)) :
    v.val.take k = w.val.take k := by
  rw [← b.recover v, ← b.recover w, ← map_take, ← map_take]
  apply map_congr_left
  intro x hx
  have inSrc := take_subset k b.src hx
  have hy := b.dest v inSrc
  have bit := (b.answer v inSrc hy).mpr rfl
  rw [← ok v x hx _ hy, eq, ok w x hx _ hy] at bit
  exact ((b.answer w inSrc hy).mp bit).symm

/-- Distinct ordered selections are all realized by valid maps. -/
theorem reachable (le : k ≤ b.src.length) (ok : b.Exact k save query) :
    ∃ states : List State, states.length = falling b.src.length k ∧ states.Nodup ∧
      ∀ state ∈ states, ∃ v : b.Order, state = save (b.message v) := by
  let trials := selections b.tgt k
  have extend (ys : {l // l ∈ trials}) : ∃ v : b.Order, v.val.take k = ys.val := by
    obtain ⟨zs, perm, first⟩ := (selection_iff (b.length_eq ▸ le : k ≤ b.tgt.length)).mp ys.property
    exact ⟨⟨zs, perm⟩, first⟩
  let complete (ys : {l // l ∈ trials}) := Classical.choose (extend ys)
  refine ⟨trials.attach.map (fun ys => save (b.message (complete ys))), ?_, ?_, ?_⟩
  · rw [length_map, length_attach, selection_count, b.length_eq]
  · have nd := selection_nodup b.tgt b.right k
    change trials.Nodup at nd
    rw [← attach_map_subtype_val trials, Nodup, pairwise_map] at nd
    rw [Nodup, pairwise_map]
    refine Pairwise.imp ?_ nd
    intro u v ne eq
    have same := b.separates ok eq
    exact ne (((Classical.choose_spec (extend u)).symm.trans same).trans
      (Classical.choose_spec (extend v)))
  · intro state hs
    obtain ⟨ys, _, rfl⟩ := mem_map.mp hs
    exact ⟨complete ys, rfl⟩

private theorem zip_first (s t : List String) (k : Nat) :
    (s.zip t).take k = (s.take k).zip (t.take k) := by
  induction k generalizing s t with
  | zero => simp
  | succ k ih => cases s <;> cases t <;> simp [ih]

/-- Matching upper bound. Saving exactly the k entries and answering by
lookup suffices, with at most the displayed number of reachable states. -/
theorem attainable (le : k ≤ b.src.length) :
    b.Exact k (fun p => p.ren.take k) (fun m x y => denote m x == y) ∧
    ∃ states : List (List Rename), states.length = falling b.src.length k ∧
      ∀ v, (b.message v).ren.take k ∈ states := by
  constructor
  · intro v x hx y hy
    have src : ((b.entries v).take k).map Rename.source = b.src.take k := by
      rw [map_take, b.sources]
    have nd : (b.src.take k).Nodup := (take_sublist k b.src).nodup b.left
    obtain ⟨e, he, eq⟩ := mem_map.mp (src.symm ▸ hx : x ∈ ((b.entries v).take k).map Rename.source)
    have short := lookup_of_mem (src.symm ▸ nd) he
    have full := lookup_of_mem (b.nd v) (take_subset k _ he)
    rw [Bool.eq_iff_iff, b.answer v (take_subset k _ hx) hy, beq_iff_eq]
    simp only [message, denote, ← eq, short, full]
  · let align (xs : List String) := ((b.src.take k).zip xs).map (fun (s,t) => Rename.mk s t)
    refine ⟨(selections b.tgt k).map align, ?_, ?_⟩
    · rw [length_map, selection_count, b.length_eq]
    · intro v
      refine mem_map.mpr ⟨v.val.take k, ?_, ?_⟩
      · exact (selection_iff (b.length_eq ▸ le : k ≤ b.tgt.length)).mpr ⟨v.val, v.property, rfl⟩
      · simp only [align, message, entries, ← map_take, zip_first]

theorem bits_needed (le : k ≤ b.src.length) (ok : b.Exact k save query) (bits : Nat)
    (alphabet : List State) (all : ∀ v, save (b.message v) ∈ alphabet)
    (fits : alphabet.length ≤ 2^bits) : falling b.src.length k ≤ 2^bits := by
  obtain ⟨states, length, unique, reach⟩ := b.reachable le ok
  have sub : states ⊆ alphabet := by
    intro x hx
    obtain ⟨v, rfl⟩ := reach x hx
    exact all v
  rw [← length]
  exact Nat.le_trans (subperm_of_subset unique sub).length_le fits

/-- Exact state capacity. The upper bound uses an index into a fixed list
known to both parties. It does not assert that enumeration is efficient. -/
theorem fits_iff (le : k ≤ b.src.length) (bits : Nat) :
    (∃ store : Piece → Fin (2^bits), ∃ ask, b.Exact k store ask) ↔
      falling b.src.length k ≤ 2^bits := by
  constructor
  · rintro ⟨store, ask, ok⟩
    exact b.bits_needed le ok bits (finRange _) (fun _ => mem_finRange _) (by simp)
  · intro fits
    obtain ⟨ok, states, length, cover⟩ := b.attainable le
    let encode (m : List Rename) : Fin (2^bits) :=
      if h : states.idxOf m < 2^bits then ⟨_, h⟩ else ⟨0, Nat.two_pow_pos _⟩
    let decode (i : Fin (2^bits)) := states[i.val]?.getD []
    have inverse (m) (hm : m ∈ states) : decode (encode m) = m := by
      have inRange := idxOf_lt_length_iff.mpr hm
      have small := Nat.lt_of_lt_of_le inRange (length.symm ▸ fits : states.length ≤ 2^bits)
      simp only [decode, encode, dif_pos small, getElem?_eq_getElem inRange,
        getElem_idxOf inRange, Option.getD_some]
    refine ⟨fun p => encode (p.ren.take k), fun i x y => denote (decode i) x == y, ?_⟩
    intro v x hx y hy
    simp only [inverse _ (cover v)]
    exact ok v x hx y hy

private def code (c : Char) (i : Nat) := String.ofList (c :: replicate i 'x')

private theorem unique_code (n : Nat) (c : Char) :
    ((range n).map (code c)).Nodup := by
  rw [Nodup, pairwise_map]
  apply Pairwise.imp _ nodup_range
  intro i j ne h
  exact ne (by simpa [code] using congrArg String.length h)

private theorem nonempty_code (n : Nat) (c : Char) :
    "" ∉ (range n).map (code c) := by
  simp [code]

private theorem apart {c d : Char} (ne : c ≠ d) (n : Nat) (i : Nat) :
    code c i ∉ (range n).map (code d) := by
  simp [code, Ne.symm ne]

/-- Families exist for every positive size. -/
def exampleFamily (n : Nat) : Family where
  src := (range (n+1)).map (code 's')
  tgt := (range (n+1)).map (code 't')
  z := code 'z' 0
  length_eq := by simp
  pos := by simp
  left := unique_code ..
  right := unique_code ..
  left_ok := nonempty_code _ _
  right_ok := nonempty_code _ _
  disjoint := by
    rw [disjoint_left]
    intro a h
    obtain ⟨i, _, rfl⟩ := mem_map.mp h
    exact apart (by decide) _ _
  nz := by decide
  zs := apart (by decide) _ _
  zt := apart (by decide) _ _

theorem all_sizes (n : Nat) : (exampleFamily n).src.length = n+1 := by simp [exampleFamily]

/-- A family of 58 names crosses 256 bits between 54 and 55 queryable
sources. Both sides use exactly the same budget, source and target. -/
theorem threshold_256 :
    (∃ store : Piece → Fin (2^256), ∃ ask, (exampleFamily 57).Exact 54 store ask) ∧
    ¬(∃ store : Piece → Fin (2^256), ∃ ask, (exampleFamily 57).Exact 55 store ask) := by
  have lo : 54 ≤ (exampleFamily 57).src.length := by rw [all_sizes]; decide
  have hi : 55 ≤ (exampleFamily 57).src.length := by rw [all_sizes]; decide
  rw [fits_iff _ lo, fits_iff _ hi, all_sizes]
  decide

end Family
end Merci.Correspondence.Capacity

#print axioms Merci.Correspondence.Capacity.Family.closed
#print axioms Merci.Correspondence.Capacity.Family.positive
#print axioms Merci.Correspondence.Capacity.Family.answer
#print axioms Merci.Correspondence.Capacity.Family.reachable
#print axioms Merci.Correspondence.Capacity.Family.attainable
#print axioms Merci.Correspondence.Capacity.Family.fits_iff
#print axioms Merci.Correspondence.Capacity.Family.threshold_256
