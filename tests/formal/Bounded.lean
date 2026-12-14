import Composition

/-!
# What can a resource-bounded linking test observe?

This extends the bundled hand-written audit with exact mathematical resource
totals. A context is separately accepted in the unbounded model. The observer
chooses finite natural ceilings and sees one Boolean. There is no fixed machine
maximum, no allocation failure and no observation of the first refusal.

`full_abstraction` gives an exact characterization for all contexts.
`shared_full_abstraction` shows that three numbers suffice in addition to
the four name sets. It suffices to test single declarations under positive
ceilings where both pieces and the added declaration each fit alone.

The ceilings below count declarations, atoms and UTF-8 bytes as in
`src/audit/correspondence.rs`. The theorem does not identify the Rust code
with this model.
-/
namespace Merci.Correspondence.Bounded
open List

def atoms (a : Artifact) : Nat := (a.map (·.atoms.length)).sum

def atomBytes : Atom → Nat
  | .value s | .reference s => s.utf8ByteSize

def bytes (a : Artifact) : Nat :=
  (a.map (fun d => d.name.utf8ByteSize + (d.atoms.map atomBytes).sum)).sum

def mapBytes (m : List Rename) : Nat :=
  (m.map (fun e => e.source.utf8ByteSize + e.target.utf8ByteSize)).sum

structure Limits where
  declarations : Nat
  atoms : Nat
  bytes : Nat
  deriving DecidableEq

/-- All three inputs are charged separately. -/
def boundedAudit (s t : Artifact) (m : List Rename) (l : Limits) : Bool :=
  audit s t m && decide (
    s.length ≤ l.declarations ∧ t.length ≤ l.declarations ∧ m.length ≤ l.declarations ∧
    atoms s ≤ l.atoms ∧ atoms t ≤ l.atoms ∧
    bytes s ≤ l.bytes ∧ bytes t ≤ l.bytes ∧ mapBytes m ≤ l.bytes)

def observe (p c : Piece) (l : Limits) : Bool :=
  boundedAudit (p.src ++ c.src) (p.tgt ++ c.tgt) (p.ren ++ c.ren) l

/-- Name sets and five counters. Some counters are derivable from name sets.
The final theorem removes the two redundant counters. -/
def Same (p q : Piece) :=
  p.Same q ∧ p.src.length = q.src.length ∧ atoms p.src = atoms q.src ∧
  bytes p.src = bytes q.src ∧ bytes p.tgt = bytes q.tgt ∧ mapBytes p.ren = mapBytes q.ren

private theorem cardinality (p : Piece) :
    p.tgt.length = p.src.length ∧ p.ren.length = p.src.length := by
  have h := p.ok
  simp only [audit, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1.1.1.2.symm, h.1.1.1.1.2.symm⟩

private theorem perm_sum {xs ys : List Nat} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap x y l =>
    simp only [sum_cons]
    omega
  | trans _ _ a b => exact a.trans b

private theorem nodup_image {a : Artifact} (f : Declaration → Declaration)
    (nd : (names a).Nodup)
    (inj : ∀ d ∈ a, ∀ e ∈ a, f d = f e → d.name = e.name) :
    (a.map f).Nodup := by
  induction a with
  | nil => simp
  | cons d ds ih =>
    simp only [names, map_cons, nodup_cons] at nd
    rw [map_cons, nodup_cons]
    refine ⟨?_, ih nd.2 (fun x hx y hy => inj x (mem_cons_of_mem _ hx) y (mem_cons_of_mem _ hy))⟩
    intro hd
    obtain ⟨e, he, eq⟩ := mem_map.mp hd
    exact nd.1 (mem_map.mpr ⟨e, he, inj e (mem_cons_of_mem _ he) d mem_cons_self eq⟩)

/-- A passing renaming preserves the total number of atoms. -/
theorem atom_count (p : Piece) : atoms p.tgt = atoms p.src := by
  obtain ⟨formed, _, _, h⟩ := audit_iff.mp p.ok
  let f (d : Declaration) : Declaration :=
    ⟨denote p.ren d.name, d.atoms.map (renameAtom (names p.src) (denote p.ren))⟩
  simp only [wellFormed, Bool.and_eq_true, decide_eq_true_eq] at formed
  have nd := nodup_image f formed.2 (fun d hd e he eq =>
    h.injective d.name (mem_map.mpr ⟨d, hd, rfl⟩) e.name (mem_map.mpr ⟨e, he, rfl⟩)
      (congrArg Declaration.name eq))
  have sub : p.src.map f ⊆ p.tgt := by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := mem_map.mp hx
    obtain ⟨⟨n, a⟩, hc, hn, ha⟩ := h.renames d hd
    change n = _ at hn
    change a = _ at ha
    subst n a
    exact hc
  have perm := (subperm_of_subset nd sub).perm_of_length_le (by simp [(cardinality p).1])
  have hsum := perm_sum (perm.map (fun d => d.atoms.length))
  simpa [atoms, map_map, Function.comp_def, f] using hsum.symm

/-- Least ceilings for a structurally successful link. -/
def required (p c : Piece) : Limits :=
  ⟨p.src.length + c.src.length, atoms p.src + atoms c.src,
    max (bytes p.src + bytes c.src)
      (max (bytes p.tgt + bytes c.tgt) (mapBytes p.ren + mapBytes c.ren))⟩

theorem observe_iff (p c : Piece) (l : Limits) :
    observe p c l = true ↔ p.linked c = true ∧
      (required p c).declarations ≤ l.declarations ∧
      (required p c).atoms ≤ l.atoms ∧ (required p c).bytes ≤ l.bytes := by
  have atSum (a b : Artifact) : atoms (a ++ b) = atoms a + atoms b := by
    simp [atoms, map_append, sum_append]
  simp only [observe, boundedAudit, Piece.linked, Bool.and_eq_true, decide_eq_true_eq,
    required, length_append, (cardinality p).1, (cardinality p).2, (cardinality c).1,
    (cardinality c).2, atSum, atom_count, bytes, mapBytes, map_append, sum_append, Nat.max_le,
    ← and_assoc, and_self]

theorem sufficient {p q : Piece} (h : Same p q) (c : Piece) (l : Limits) :
    observe p c l = observe q c l := by
  obtain ⟨shape, dc, ac, s, t, m⟩ := h
  rw [Bool.eq_iff_iff, observe_iff, observe_iff, (Piece.full_abstraction p q).mp shape c]
  simp only [required, dc, ac, s, t, m]

/-- The hypothesis uses only single-declaration contexts. -/
def Agree (p q : Piece) : Prop :=
  ∀ c : Piece, c.src.length = 1 → ∀ l, observe p c l = observe q c l

private theorem at_required (p c : Piece) (h : p.linked c) :
    observe p c (required p c) = true :=
  (observe_iff ..).mpr ⟨h, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

private theorem same_shape {p q : Piece} (h : Agree p q) : p.Same q := by
  apply Piece.singleton_complete
  intro c hc
  rw [Bool.eq_iff_iff]
  constructor
  · intro hp
    have ok := at_required p c hp
    rw [h c hc] at ok
    exact ((observe_iff ..).mp ok).1
  · intro hq
    have ok := at_required q c hq
    rw [← h c hc] at ok
    exact ((observe_iff ..).mp ok).1

private theorem same_required {p q : Piece} (h : Agree p q) (c : Piece)
    (one : c.src.length = 1) (ok : p.linked c) :
    required p c = required q c := by
  have okq := ok
  rw [(Piece.full_abstraction p q).mp (same_shape h) c] at okq
  have hp := at_required p c ok
  have hq := at_required q c okq
  rw [h c one] at hp
  rw [← h c one] at hq
  have ⟨_, a, b, d⟩ := (observe_iff ..).mp hp
  have ⟨_, e, f, g⟩ := (observe_iff ..).mp hq
  change Limits.mk (required p c).declarations (required p c).atoms (required p c).bytes = _
  rw [Nat.le_antisymm e a, Nat.le_antisymm f b, Nat.le_antisymm g d]

private def selfProbe (s t : String) (hs : s ≠ "") (ht : t ≠ "") : Piece where
  src := [⟨s, [.reference s]⟩]
  tgt := [⟨t, [.reference t]⟩]
  ren := [⟨s, t⟩]
  ok := by
    simp [audit, wellFormed, names, bodiesCorrespond, lookup_cons, find_cons, corresponds,
      hs, ht]

private def mapProbe (s : String) (hs : s ≠ "") : Piece where
  src := [⟨s, [.value ""]⟩]
  tgt := [⟨s, [.value ""]⟩]
  ren := [⟨s, s⟩]
  ok := by
    simp [audit, wellFormed, names, bodiesCorrespond, lookup_cons, find_cons, corresponds, hs]

private def Fresh (p : Piece) (r : String) : Prop :=
  ¬p.defines r ∧ ¬p.exportsName r ∧ ¬p.importsName r

private theorem self_ok (p : Piece) {s t : String} (hs : s ≠ "") (ht : t ≠ "")
    (fs : Fresh p s) (ft : Fresh p t) : p.linked (selfProbe s t hs ht) = true := by
  rw [Piece.linked_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr eq
    have same : r = s := by simpa [Piece.defines, names, selfProbe] using eq
    exact fs.1 (same ▸ hr)
  · intro r hr eq
    have same : r = t := by simpa [Piece.exportsName, names, selfProbe] using eq
    exact ft.2.1 (same ▸ hr)
  · rintro r hr ⟨dom, _⟩
    have endpoints : r = s ∨ r = t := by
      simpa [Piece.defines, Piece.exportsName, names, selfProbe] using dom
    exact endpoints.elim (fun e => fs.2.2 (e ▸ hr)) (fun e => ft.2.2 (e ▸ hr))
  · intro r hr
    have : r ≠ s ∧ r = s := by
      simpa [Free, names, selfProbe] using hr.2
    exact absurd this.2 this.1

private theorem map_ok (p : Piece) {s : String} (hs : s ≠ "")
    (fs : Fresh p s) : p.linked (mapProbe s hs) = true := by
  rw [Piece.linked_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr eq
    have same : r = s := by simpa [Piece.defines, names, mapProbe] using eq
    exact fs.1 (same ▸ hr)
  · intro r hr eq
    have same : r = s := by simpa [Piece.exportsName, names, mapProbe] using eq
    exact fs.2.1 (same ▸ hr)
  · rintro r hr ⟨dom, _⟩
    have eq : r = s := by simpa [Piece.defines, Piece.exportsName, names, mapProbe] using dom
    exact fs.2.2 (eq ▸ hr)
  · simp [Piece.importsName, Free, mapProbe]

private def stretch : Nat → String
  | 0 => ""
  | n + 1 => stretch n ++ "a"

private theorem stretch_size (n : Nat) : (stretch n).utf8ByteSize = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [stretch, String.utf8ByteSize_append, ih]
    rfl

private theorem fresh (p : Piece) (n : Nat) :
    ∃ s : String, s ≠ "" ∧ Fresh p s ∧ n < s.utf8ByteSize := by
  let l := names p.src ++ names p.tgt ++ p.src.flatMap (fun d => d.atoms.map (fun
    | .value _ => ""
    | .reference r => r))
  let bound (l : List String) := l.foldr (fun s k => max s.utf8ByteSize k) n
  have large (xs : List String) (r : String) (hr : r ∈ xs) : r.utf8ByteSize ≤ bound xs := by
    induction xs with
    | nil => simp at hr
    | cons a xs ih =>
      change r.utf8ByteSize ≤ max a.utf8ByteSize (bound xs)
      rcases mem_cons.mp hr with rfl | e
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih e) (Nat.le_max_right _ _)
  let s := stretch (n + bound l + 1)
  have size : s.utf8ByteSize = n + bound l + 1 := stretch_size _
  have out : s ∉ l := by
    intro h
    have lt := large l s h
    omega
  refine ⟨s, ?_, ⟨?_, ?_, ?_⟩, by omega⟩
  · rw [Ne, ← String.utf8ByteSize_eq_zero_iff]
    omega
  · exact fun h => out (mem_append_left _ (mem_append_left _ h))
  · exact fun h => out (mem_append_left _ (mem_append_right _ h))
  · rintro ⟨_, _, d, hd, hr⟩
    exact out (mem_append_right _ (mem_flatMap.mpr ⟨d, hd, mem_map.mpr ⟨_, hr, rfl⟩⟩))

/-- A fresh singleton with a short self-reference on one side and a
sufficiently long one on the other isolates that side's byte count.
An identity map on a long name with an empty value isolates the map. -/
theorem necessary {p q : Piece} (h : Agree p q) : Same p q := by
  obtain ⟨s, hs, fs, _⟩ := fresh p 0
  let bound := bytes p.src + bytes q.src + bytes p.tgt + bytes q.tgt +
    mapBytes p.ren + mapBytes q.ren + s.utf8ByteSize
  obtain ⟨t, ht, ft, big⟩ := fresh p bound
  have largeS := same_required h _ rfl (self_ok p ht hs ft fs)
  have largeT := same_required h _ rfl (self_ok p hs ht fs ft)
  have largeM := same_required h _ rfl (map_ok p ht ft)
  have count := congrArg Limits.declarations largeM
  have atom := congrArg Limits.atoms largeM
  have sb := congrArg Limits.bytes largeS
  have tb := congrArg Limits.bytes largeT
  have mb := congrArg Limits.bytes largeM
  simp only [required, bytes, mapBytes, map_cons, map_nil, sum_cons, sum_nil, Nat.add_zero,
    selfProbe, mapProbe, atomBytes, String.utf8ByteSize_empty] at sb tb mb
  refine ⟨same_shape h, Nat.add_right_cancel count, Nat.add_right_cancel atom, ?_, ?_, ?_⟩
  all_goals
    unfold bound at big
    simp only [bytes, mapBytes] at big ⊢
  · clear tb mb
    omega
  · clear sb mb
    omega
  · clear sb tb
    omega

/-- Agreement in every single-declaration experiment is already complete. -/
theorem singleton_iff (p q : Piece) : Same p q ↔ Agree p q :=
  ⟨fun h c _ l => sufficient h c l, necessary⟩

theorem full_abstraction (p q : Piece) :
    Same p q ↔ ∀ c : Piece, ∀ l, observe p c l = observe q c l :=
  ⟨sufficient, fun h => necessary (fun c _ l => h c l)⟩

theorem singleton_separator (p q : Piece) (diff : ¬ Same p q) :
    ∃ c : Piece, c.src.length = 1 ∧ ∃ l, observe p c l ≠ observe q c l := by
  apply Classical.byContradiction
  intro none
  apply diff
  exact necessary (fun c hc l => Classical.byContradiction fun ne => none ⟨c, hc, l, ne⟩)

/-- Any successful link leaves enough room for the context by itself. -/
theorem context_fits {p c : Piece} {l : Limits} (ok : observe p c l = true) :
    boundedAudit c.src c.tgt c.ren l = true := by
  simp only [observe, boundedAudit, Bool.and_eq_true, decide_eq_true_eq, length_append,
    atoms, bytes, mapBytes, map_append, sum_append] at ok ⊢
  exact ⟨c.ok, by omega⟩

def Positive (l : Limits) : Prop :=
  0 < l.declarations ∧ 0 < l.atoms ∧ 0 < l.bytes

private theorem names_perm {a b : Artifact} (ha : wellFormed a) (hb : wellFormed b)
    (h : ∀ r, r ∈ names a ↔ r ∈ names b) : (names a).Perm (names b) := by
  simp only [wellFormed, Bool.and_eq_true, decide_eq_true_eq] at ha hb
  have ab := subperm_of_subset ha.2 (l₂ := names b) (fun r => (h r).mp)
  have ba := subperm_of_subset hb.2 (l₂ := names a) (fun r => (h r).mpr)
  exact ab.perm_of_length_le ba.length_le

private theorem targets (p : Piece) :
    (p.ren.map (·.target)).Perm (names p.tgt) := by
  have ok := p.ok
  simp only [audit, Bool.and_eq_true, decide_eq_true_eq, all_eq_true] at ok
  apply (subperm_of_subset ok.1.2 _).perm_of_length_le
  · simp [names, (cardinality p).1, (cardinality p).2]
  · intro r hr
    obtain ⟨e, he, rfl⟩ := mem_map.mp hr
    exact (ok.1.1.1.2 e he).2

private theorem split_map (m : List Rename) :
    mapBytes m = ((m.map (·.source)).map String.utf8ByteSize).sum +
      ((m.map (·.target)).map String.utf8ByteSize).sum := by
  induction m with
  | nil => rfl
  | cons x xs ih =>
    simp only [mapBytes, map_cons, sum_cons] at ih ⊢
    omega

/-- The map contains every source and target name exactly once. -/
theorem map_bytes_eq (p : Piece) :
    mapBytes p.ren = ((names p.src).map String.utf8ByteSize).sum +
      ((names p.tgt).map String.utf8ByteSize).sum := by
  rw [split_map, perm_sum ((audit_sound p.ok).1.map String.utf8ByteSize),
    perm_sum ((targets p).map String.utf8ByteSize)]

/-- Only three numerical fields need to be added to the unbounded interface.
Declaration count and map bytes already follow from its name sets. -/
def Reduced (p q : Piece) : Prop :=
  p.Same q ∧ atoms p.src = atoms q.src ∧ bytes p.src = bytes q.src ∧ bytes p.tgt = bytes q.tgt

theorem reduced_iff (p q : Piece) : Reduced p q ↔ Same p q := by
  constructor
  · rintro ⟨h, ha, hs, ht⟩
    have pa := audit_iff.mp p.ok
    have qa := audit_iff.mp q.ok
    have s := names_perm pa.1 qa.1 h.1
    have t := names_perm pa.2.1 qa.2.1 h.2.1
    refine ⟨h, by simpa [names] using s.length_eq, ha, hs, ht, ?_⟩
    rw [map_bytes_eq p, map_bytes_eq q, perm_sum (s.map String.utf8ByteSize),
      perm_sum (t.map String.utf8ByteSize)]
  · rintro ⟨h, _, ha, hs, ht, _⟩
    exact ⟨h, ha, hs, ht⟩

def fits (p : Piece) (l : Limits) := boundedAudit p.src p.tgt p.ren l = true

private theorem costs {a : Artifact} (ok : wellFormed a) :
    0 < a.length ∧ 0 < atoms a ∧ 0 < bytes a ∧
      0 < ((names a).map String.utf8ByteSize).sum := by
  cases a with
  | nil => simp [wellFormed] at ok
  | cons d ds =>
    simp only [wellFormed, Bool.and_eq_true, all_cons, Bool.not_eq_true'] at ok
    have hn := ok.1.2.1.1
    have ha := ok.1.2.1.2
    have name : d.name.utf8ByteSize ≠ 0 := by
      intro eq
      rw [String.utf8ByteSize_eq_zero_iff.mp eq] at hn
      cases hn
    have len : 0 < d.atoms.length := by
      cases he : d.atoms <;> simp_all
    simp only [atoms, bytes, names, length_cons, map_cons, sum_cons]
    omega

private def lower (p : Piece) : Limits :=
  ⟨p.src.length, atoms p.src, max (bytes p.src) (max (bytes p.tgt) (mapBytes p.ren))⟩

private theorem fits_iff (p : Piece) (l : Limits) :
    fits p l ↔ (lower p).declarations ≤ l.declarations ∧
      (lower p).atoms ≤ l.atoms ∧ (lower p).bytes ≤ l.bytes := by
  obtain ⟨ht, hm⟩ := cardinality p
  simp only [fits, boundedAudit, p.ok, Bool.true_and, decide_eq_true_eq, lower, ht, hm,
    atom_count, Nat.max_le, ← and_assoc, and_self]

private theorem more (p c : Piece) :
    (lower p).declarations < (required p c).declarations ∧
    (lower p).atoms < (required p c).atoms ∧ (lower p).bytes < (required p c).bytes := by
  have ⟨a, b, d, n⟩ := costs (audit_iff.mp c.ok).1
  have e := (costs (audit_iff.mp c.ok).2.1).2.2.1
  have m : 0 < mapBytes c.ren := by
    rw [map_bytes_eq]
    omega
  simp only [lower, required]
  omega

/-- A fixed cap can collapse distinct summaries. A piece using the last
    available unit of any resource rejects every nonempty extension. -/
theorem exhausted (p c : Piece) (l : Limits)
    (full : l.declarations ≤ p.src.length ∨ l.atoms ≤ atoms p.src ∨
      l.bytes ≤ max (bytes p.src) (max (bytes p.tgt) (mapBytes p.ren))) :
    observe p c l = false := by
  have h := more p c
  simp only [lower] at h
  rw [← Bool.not_eq_true, observe_iff]
  omega

private def raised (p : Piece) (l : Limits) : Limits :=
  ⟨max (lower p).declarations l.declarations,
    max (lower p).atoms l.atoms, max (lower p).bytes l.bytes⟩

/-- Raise each ceiling just enough for a given piece by itself. Every
context consumes strictly positive resources on all axes. A joint refusal
involving that piece therefore remains a refusal. -/
private theorem raise_for (p q c : Piece) (l : Limits)
    (hp : observe p c l = true) (hq : observe q c l = false) :
    ∃ l', Positive l' ∧ fits p l' ∧ fits q l' ∧ fits c l' ∧
      observe p c l' ≠ observe q c l' := by
  have lhs := (observe_iff ..).mp hp
  have inc := more p c
  have gap := more q c
  let k := raised q l
  have ok : observe p c k := by
    rw [observe_iff]
    unfold k raised
    exact ⟨lhs.1, Nat.le_trans lhs.2.1 (Nat.le_max_right _ _),
      Nat.le_trans lhs.2.2.1 (Nat.le_max_right _ _),
      Nat.le_trans lhs.2.2.2 (Nat.le_max_right _ _)⟩
  refine ⟨k, ?_, ?_, ?_, context_fits ok, ?_⟩
  · have ⟨hd, ha, hb, _⟩ := costs (audit_iff.mp q.ok).1
    simp only [Positive, k, raised, lower]
    omega
  · rw [fits_iff]
    simp only [k, raised]
    omega
  · rw [fits_iff]
    exact ⟨Nat.le_max_left _ _, Nat.le_max_left _ _, Nat.le_max_left _ _⟩
  · intro same
    rw [same, observe_iff] at ok
    have q0 : observe q c l = true := by
      rw [observe_iff]
      simp only [k, raised] at ok
      exact ⟨ok.1, by omega⟩
    rw [q0] at hq
    contradiction

theorem shared_separator (p q : Piece) (diff : ¬ Reduced p q) :
    ∃ c : Piece, c.src.length = 1 ∧ ∃ l, Positive l ∧
      fits p l ∧ fits q l ∧ fits c l ∧ observe p c l ≠ observe q c l := by
  obtain ⟨c, hc, l, ne⟩ := singleton_separator p q (fun h => diff ((reduced_iff p q).mpr h))
  refine ⟨c, hc, ?_⟩
  cases hp : observe p c l <;> cases hq : observe q c l
  · exact absurd (hp.trans hq.symm) ne
  · obtain ⟨k, pos, b, a, d, neq⟩ := raise_for q p c l hq hp
    exact ⟨k, pos, a, b, d, Ne.symm neq⟩
  · exact raise_for p q c l hp hq
  · exact absurd (hp.trans hq.symm) ne

/-- Restricting comparisons to shared budgets at which all three inputs
separately pass preserves the exact equivalence. -/
theorem shared_full_abstraction (p q : Piece) :
    Reduced p q ↔ ∀ c : Piece, c.src.length = 1 → ∀ l, Positive l →
      fits p l → fits q l → fits c l → observe p c l = observe q c l := by
  refine ⟨fun h c _ l _ _ _ _ => sufficient ((reduced_iff p q).mp h) c l, fun h => ?_⟩
  apply Classical.byContradiction
  intro diff
  obtain ⟨c, hc, l, hl, a, b, d, ne⟩ := shared_separator p q diff
  exact ne (h c hc l hl a b d)

end Merci.Correspondence.Bounded
#print axioms Merci.Correspondence.Bounded.atom_count
#print axioms Merci.Correspondence.Bounded.observe_iff
#print axioms Merci.Correspondence.Bounded.full_abstraction
#print axioms Merci.Correspondence.Bounded.singleton_separator
#print axioms Merci.Correspondence.Bounded.exhausted
#print axioms Merci.Correspondence.Bounded.shared_separator
#print axioms Merci.Correspondence.Bounded.shared_full_abstraction
