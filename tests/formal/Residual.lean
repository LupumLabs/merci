import Bounded

/-!
# Persistent state after an accepted prefix

Suffixes need not pass, be well formed, have a total map, or even be nonempty.
The observation is the Boolean decision of the whole audit. This is a statement
about complete, already resolved encodings and the Lean model.
-/
namespace Merci.Correspondence.Residual
open List

def append (p : Piece) (s t : Artifact) (m : List Rename) : Bool :=
  audit (p.src ++ s) (p.tgt ++ t) (p.ren ++ m)

/-- Graph equality and the nonempty names on which capture matters. -/
def Same (p q : Piece) : Prop :=
  lookup p.ren = lookup q.ren ∧ ∀ x, p.importsName x ↔ q.importsName x

variable {p q : Piece} {s t : Artifact} {m : List Rename}

@[simp] private theorem names_add (a b : Artifact) :
    names (a ++ b) = names a ++ names b := by simp [names]

private theorem distinct {a : Artifact} (h : wellFormed a) :
    (names a).Nodup := by
  simp only [wellFormed, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

private theorem inside (p : Piece) {x : String} (hx : p.defines x) :
    lookup p.ren x = some (denote p.ren x) := by
  obtain ⟨f, _, perm, _⟩ := audit_iff.mp p.ok
  obtain ⟨e, he, rfl⟩ := mem_map.mp (perm.mem_iff.mpr hx)
  simp [denote, lookup_of_mem (perm.nodup_iff.mpr (distinct f)) he]

private theorem outside (p : Piece) {x : String} (hx : ¬p.defines x) :
    lookup p.ren x = none := by
  cases h : lookup p.ren x with
  | none => rfl
  | some y =>
    obtain ⟨e, he, rfl, _⟩ := lookup_eq_some h
    exact absurd ((audit_sound p.ok).1.mem_iff.mp (mem_map.mpr ⟨e, he, rfl⟩)) hx

private theorem lookup_append (a b : List Rename) (x : String) :
    lookup (a ++ b) x = (lookup a x).or (lookup b x) := by
  unfold lookup
  rw [find?_append]
  cases a.find? (·.source == x) <;> rfl

private theorem keeps (p : Piece) (m : List Rename) {x : String} (h : p.defines x) :
    denote (p.ren ++ m) x = denote p.ren x := by
  unfold denote
  rw [lookup_append, inside p h]
  rfl

private theorem shape (h : Same p q) : p.Same q := by
  have ds : ∀ x, p.defines x ↔ q.defines x := by
    intro x
    by_cases hp : p.defines x <;> by_cases hq : q.defines x
    · exact iff_of_true hp hq
    · have eq := congrFun h.1 x
      rw [inside p hp, outside q hq] at eq
      contradiction
    · have eq := congrFun h.1 x
      rw [outside p hp, inside q hq] at eq
      contradiction
    · exact iff_of_false hp hq
  have image (r : Piece) (x : String) :
      r.exportsName x ↔ ∃ a, r.defines a ∧ denote r.ren a = x :=
    ⟨(audit_sound r.ok).2.surjective x, by
      rintro ⟨a, ha, rfl⟩
      exact (audit_sound r.ok).2.maps a ha⟩
  have ts : ∀ x, p.exportsName x ↔ q.exportsName x := by
    intro x
    rw [image p, image q]
    simp only [ds, denote, h.1]
  exact ⟨ds, ts, h.2, by simp only [Piece.moved, Piece.fixed, ds, ts, denote, h.1, iff_self,
    implies_true]⟩

private theorem swap_head {a b c : Artifact}
    (fb : wellFormed b) (eq : ∀ x, x ∈ names a ↔ x ∈ names b)
    (h : wellFormed (a ++ c)) : wellFormed (b ++ c) := by
  simp only [wellFormed, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, names_add,
    nodup_append, all_append] at h fb ⊢
  refine ⟨⟨?_, fb.1.2, h.1.2.2⟩, fb.2, h.2.2.1, fun x hx => h.2.2.2 x ((eq x).mpr hx)⟩
  cases b <;> simp_all

/-- A global success specifies the renamed body uniquely, including every
external reference occurring in the prefix. -/
private theorem prefix_rule (h : append p s t m = true) :
    Stable p.src (p.src ++ s) (p.tgt ++ t) (denote (p.ren ++ m)) := by
  obtain ⟨_, ft, _, whole⟩ := audit_iff.mp h
  rintro r ⟨out, d, hd, hr⟩
  have hd' := mem_append_left s hd
  refine ⟨fun new => ?_, whole.uncaptured d hd' r hr⟩
  obtain ⟨c, hc, cn, cb⟩ := (audit_sound p.ok).2.renames d hd
  obtain ⟨w, hw, wn, wb⟩ := whole.renames d hd'
  have same : c = w := by
    have fc := find_of_mem (distinct ft) (mem_append_left t hc)
    rw [cn, ← keeps p m (mem_map.mpr ⟨d, hd, rfl⟩), ← wn,
      find_of_mem (distinct ft) hw] at fc
    exact (Option.some.inj fc).symm
  subst w
  have ea := map_eq_map_iff.mp (wb.symm.trans cb) _ hr
  simpa only [renameAtom, new, out, if_true, if_false, Atom.reference.injEq] using ea

private theorem transfer (h : Same p q) (ok : append p s t m = true) :
    append q s t m = true := by
  obtain ⟨fs, ft, pm, whole⟩ := audit_iff.mp ok
  obtain ⟨qs, qt, qm, qr⟩ := audit_iff.mp q.ok
  obtain ⟨ds, ts, im, _⟩ := shape h
  have ns (x) : x ∈ names (p.src ++ s) ↔ x ∈ names (q.src ++ s) := by
    simp only [names_add, mem_append]
    exact or_congr (ds x) Iff.rfl
  have nt (x) : x ∈ names (p.tgt ++ t) ↔ x ∈ names (q.tgt ++ t) := by
    simp only [names_add, mem_append]
    exact or_congr (ts x) Iff.rfl
  have dm : denote (p.ren ++ m) = denote (q.ren ++ m) := by
    funext x
    simp only [denote, lookup_append, h.1]
  have atomeq : renameAtom (names (p.src ++ s)) (denote (p.ren ++ m)) =
      renameAtom (names (q.src ++ s)) (denote (q.ren ++ m)) := by
    funext a
    cases a <;> simp only [renameAtom, ns, dm]
  have rstable := prefix_rule ok
  let linked : Piece := ⟨p.src ++ s, p.tgt ++ t, p.ren ++ m, ok⟩
  have stable : Stable q.src (q.src ++ s) (q.tgt ++ t) (denote (q.ren ++ m)) := by
    intro r hr
    constructor
    · intro hi
      have insideP := (ns r).mpr hi
      have ne : r ≠ "" := linked.defines_nonempty insideP
      rw [← dm]
      exact (rstable r ((im r).mpr ⟨ne, hr⟩).2).1 insideP
    · intro ho ht
      have ht' := (nt r).mpr ht
      have ne : r ≠ "" := linked.exports_nonempty ht'
      exact (rstable r ((im r).mpr ⟨ne, hr⟩).2).2 (fun i => ho ((ns r).mp i)) ht'
  refine audit_complete (swap_head qs ds fs) (swap_head qt ts ft) ?_ ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [map_append, names_add] at pm ⊢
    have perm := ((audit_sound p.ok).1.symm.append_right _).trans pm
    exact qm.append ((perm_append_left_iff _).mp perm)
  · intro x hx
    rw [← dm]
    exact (nt _).mp (whole.maps _ ((ns _).mpr hx))
  · intro x hx y hy he
    rw [← dm] at he
    exact whole.injective _ ((ns _).mpr hx) _ ((ns _).mpr hy) he
  · intro y hy
    obtain ⟨x, hx, he⟩ := whole.surjective _ ((nt _).mpr hy)
    exact ⟨x, (ns _).mp hx, by rw [← dm, he]⟩
  · intro d hd
    rcases mem_append.mp hd with hd | hd
    · obtain ⟨c, hc, hn, hb⟩ := qr.renames d hd
      refine ⟨c, mem_append_left _ hc, hn.trans (keeps q m (mem_map.mpr ⟨d, hd, rfl⟩)).symm,
        hb.trans ?_⟩
      apply map_congr_left
      intro a ha
      cases a with
      | value _ => rfl
      | reference r =>
        by_cases hi : r ∈ names q.src
        · simp [renameAtom, hi, keeps q m hi]
        · by_cases hi' : r ∈ names (q.src ++ s)
          · simp only [renameAtom, hi, hi', if_true, if_false, (stable r ⟨hi, d, hd, ha⟩).1 hi']
          · simp only [renameAtom, hi, hi', if_false]
    · obtain ⟨c, hc, hn, hb⟩ := whole.renames d (mem_append_right _ hd)
      rw [dm] at hn
      rw [atomeq] at hb
      refine ⟨c, mem_append_right _ ?_, hn, hb⟩
      rcases mem_append.mp hc with hc | hc
      · obtain ⟨x, hx, ex⟩ := (audit_sound p.ok).2.surjective _ (mem_map.mpr ⟨c, hc, rfl⟩)
        rw [← dm] at hn
        have xe := whole.injective _ (by rw [names_add]; exact mem_append_left _ hx)
          d.name (mem_map.mpr ⟨d, mem_append_right _ hd, rfl⟩)
          (((keeps p m hx).trans ex).trans hn)
        have nd := distinct fs
        rw [names_add, nodup_append] at nd
        exact absurd xe (nd.2.2 x hx d.name (mem_map.mpr ⟨d, hd, rfl⟩))
      · exact hc
  · intro d hd r hr ho ht
    rcases mem_append.mp hd with hd | hd
    · exact (stable r ⟨fun hi => ho (by rw [names_add]; exact mem_append_left _ hi),
        d, hd, hr⟩).2 ho ht
    · exact whole.uncaptured d (mem_append_right _ hd) r hr (fun hi => ho ((ns r).mp hi))
        ((nt _).mpr ht)

theorem sufficient (h : Same p q) (s t : Artifact) (m : List Rename) :
    append p s t m = append q s t m := by
  rw [Bool.eq_iff_iff]
  exact ⟨transfer h, transfer ⟨h.1.symm, fun x => (h.2 x).symm⟩⟩

def readName (z x : String) : Artifact := [⟨z, [.reference x]⟩]

private theorem add_reader {a : Artifact} {z : String} (x : String)
    (f : wellFormed a) (nz : z ≠ "") (fresh : z ∉ names a) :
    wellFormed (a ++ readName z x) := by
  simp only [wellFormed, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    names_add, nodup_append, all_append] at f ⊢
  refine ⟨⟨?_, f.1.2, ?_⟩, f.2, ?_, ?_⟩
  · cases a <;> rfl
  · simp [readName, nz]
  · simp [names, readName]
  · simp only [readName, names, map_cons, map_nil, mem_singleton, forall_eq]
    rintro a ha rfl
    exact fresh ha

/-- A one-atom client can ask for *any* entry of the map. No freshness
assumption is needed for the prefix's external references. -/
theorem reader_iff (p : Piece) {z x y : String} (nz : z ≠ "")
    (zs : ¬p.defines z) (zt : ¬p.exportsName z) (hx : p.defines x) :
    append p (readName z x) (readName z y) [⟨z,z⟩] = true ↔ denote p.ren x = y := by
  obtain ⟨fs, ft, pm, hr⟩ := audit_iff.mp p.ok
  have name (a : Artifact) (b r : String) :
      r ∈ names (a ++ readName z b) ↔ r ∈ names a ∨ r = z := by
    simp [readName, names]
  have fix : denote (p.ren ++ [⟨z,z⟩]) z = z := by
    simp [denote, lookup_append, outside p zs, lookup_cons]
  have ref : renameAtom (names (p.src ++ readName z x)) (denote (p.ren ++ [⟨z,z⟩])) (.reference x) =
      .reference (denote p.ren x) := by
    rw [renameAtom, if_pos ((name _ _ _).mpr (.inl hx)), keeps p _ hx]
  constructor
  · intro ok
    obtain ⟨_, _, _, h⟩ := audit_iff.mp ok
    obtain ⟨d, hd, hn, hb⟩ := h.renames ⟨z, [.reference x]⟩ (mem_append_right _ mem_cons_self)
    have dn : d.name = z := hn.trans fix
    rcases mem_append.mp hd with hd | hd
    · exact absurd (mem_map.mpr ⟨d, hd, dn⟩) zt
    · obtain rfl := mem_singleton.mp hd
      simp only [map_cons, map_nil, ref, cons.injEq, Atom.reference.injEq, and_true] at hb
      exact hb.symm
  · rintro rfl
    refine audit_complete (add_reader x fs nz zs) (add_reader _ ft nz zt) ?_ ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [map_append, names_add]
      exact pm.append_right [z]
    · intro r hi
      rw [name] at hi ⊢
      rcases hi with hi | rfl
      · rw [keeps p _ hi]
        exact .inl (hr.maps _ hi)
      · exact .inr fix
    · intro r hi s hj he
      rw [name] at hi hj
      rcases hi with hi | rfl <;> rcases hj with hj | rfl
      · rw [keeps p _ hi, keeps p _ hj] at he
        exact hr.injective _ hi _ hj he
      · rw [keeps p _ hi, fix] at he
        exact absurd (he ▸ hr.maps _ hi) zt
      · rw [keeps p _ hj, fix] at he
        exact absurd (he.symm ▸ hr.maps _ hj) zt
      · rfl
    · intro r hi
      rw [name] at hi
      rcases hi with hi | rfl
      · obtain ⟨a, ha, he⟩ := hr.surjective _ hi
        exact ⟨a, (name _ _ _).mpr (.inl ha), (keeps p _ ha).trans he⟩
      · exact ⟨_, (name _ _ _).mpr (.inr rfl), fix⟩
    · intro d hd
      rcases mem_append.mp hd with hd | hd
      · obtain ⟨c, hc, cn, cb⟩ := hr.renames _ hd
        refine ⟨c, mem_append_left _ hc,
          cn.trans (keeps p _ (mem_map.mpr ⟨d, hd, rfl⟩)).symm, cb.trans ?_⟩
        apply map_congr_left
        intro a _
        cases a with
        | value => rfl
        | reference r =>
          by_cases hi : r ∈ names p.src
          · simp only [renameAtom, name, hi, if_true, true_or, keeps p _ hi]
          · by_cases eq : r = z
            · subst r
              simp only [renameAtom, name, hi, if_true, if_false, or_true, fix]
            · simp only [renameAtom, name, hi, eq, or_false, if_false]
      · obtain rfl := mem_singleton.mp hd
        exact ⟨_, mem_append_right _ mem_cons_self, fix.symm, congrArg (fun a => [a]) ref.symm⟩
    · intro d hd r hr' out tin
      rw [name, not_or] at out
      rw [name] at tin
      rcases mem_append.mp hd with hd | hd
      · exact hr.uncaptured d hd r hr' out.1 (tin.resolve_right out.2)
      · obtain rfl := mem_singleton.mp hd
        have eq : r = x := Atom.reference.inj (mem_singleton.mp hr')
        exact out.1 (eq.symm ▸ hx)

private theorem spare (xs : List String) : ∃ z : String, z ∉ xs := by
  let cost (l : List String) := (l.map String.length).sum
  have upper (l : List String) (x : String) (hx : x ∈ l) : x.length ≤ cost l := by
    induction l with
    | nil => simp at hx
    | cons a as ih =>
      change x.length ≤ a.length + cost as
      rcases mem_cons.mp hx with rfl | h
      · omega
      · exact Nat.le_trans (ih h) (Nat.le_add_left ..)
  refine ⟨String.ofList (replicate (cost xs + 1) 'z'), fun h => ?_⟩
  have hu := upper xs _ h
  simp at hu
  omega

def Singleton (s t : Artifact) (m : List Rename) :=
  s.length = 1 ∧ t.length = 1 ∧ m.length = 1

private theorem singleton_piece (c : Piece) (one : c.src.length = 1) :
    Singleton c.src c.tgt c.ren := by
  have h := c.ok
  simp only [audit, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨one, h.1.1.1.1.1.2.symm.trans one, h.1.1.1.1.2.symm.trans one⟩

theorem necessary (obs : ∀ s t m, Singleton s t m → append p s t m = append q s t m) :
    Same p q := by
  have closed := Piece.singleton_complete p q
    (fun c one => obs _ _ _ (singleton_piece c one))
  refine ⟨?_, closed.2.2.1⟩
  obtain ⟨z, hz⟩ := spare ("" :: (names p.src ++ names p.tgt ++ names q.src ++ names q.tgt))
  simp only [mem_cons, mem_append, not_or] at hz
  funext x
  by_cases hx : p.defines x
  · have hy := (closed.1 x).mp hx
    have yes := (reader_iff p hz.1 hz.2.1.1.1 hz.2.1.1.2 hx).mpr rfl
    rw [obs _ _ _ ⟨rfl,rfl,rfl⟩] at yes
    have eq := (reader_iff q hz.1 hz.2.1.2 hz.2.2 hy).mp yes
    rw [inside p hx, inside q hy, eq]
  · rw [outside p hx, outside q (fun hy => hx ((closed.1 x).mpr hy))]

/-- Exact residual equivalence for arbitrary raw continuations. -/
theorem full_abstraction (p q : Piece) :
    Same p q ↔ ∀ s t m, append p s t m = append q s t m :=
  ⟨sufficient, fun h => necessary fun s t m _ => h s t m⟩

theorem singleton_separator (p q : Piece) (ne : ¬ Same p q) :
    ∃ s t m, Singleton s t m ∧ append p s t m ≠ append q s t m := by
  apply Classical.byContradiction
  intro none
  exact ne (necessary fun s t m h => Classical.byContradiction fun e => none ⟨s,t,m,h,e⟩)

namespace Costs
open Bounded

def observe (p : Piece) (s t : Artifact) (m : List Rename) (l : Limits) : Bool :=
  boundedAudit (p.src ++ s) (p.tgt ++ t) (p.ren ++ m) l

def Same (p q : Piece) :=
  Residual.Same p q ∧ atoms p.src = atoms q.src ∧
    bytes p.src = bytes q.src ∧ bytes p.tgt = bytes q.tgt

theorem sufficient (h : Same p q) (s t : Artifact) (m : List Rename) (l : Limits) :
    observe p s t m l = observe q s t m l := by
  obtain ⟨hs, a, b, c⟩ := h
  obtain ⟨_, len, _, _, _, d⟩ := (reduced_iff p q).mp ⟨shape hs, a, b, c⟩
  have size (r : Piece) : r.tgt.length = r.src.length ∧ r.ren.length = r.src.length := by
    have h := r.ok
    simp only [audit, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1.1.1.1.1.2.symm, h.1.1.1.1.2.symm⟩
  have atom_add (u v : Artifact) : atoms (u ++ v) = atoms u + atoms v := by
    simp [atoms, map_append, sum_append]
  have byte_add (u v : Artifact) : bytes (u ++ v) = bytes u + bytes v := by
    simp [bytes, map_append, sum_append]
  have map_add (u v : List Rename) : mapBytes (u ++ v) = mapBytes u + mapBytes v := by
    simp [mapBytes, map_append, sum_append]
  have eq := Residual.sufficient hs s t m
  unfold append at eq
  simp only [observe, boundedAudit, eq, length_append, (size p).1, (size p).2,
    (size q).1, (size q).2, atom_add, byte_add, map_add, atom_count, len, a, b, c, d]

private theorem eventually (ok : append p s t m = true) :
    ∃ l, observe p s t m l = true := by
  let a := p.src ++ s
  let b := p.tgt ++ t
  let r := p.ren ++ m
  refine ⟨⟨a.length + b.length + r.length, atoms a + atoms b,
         bytes a + bytes b + mapBytes r⟩, ?_⟩
  change boundedAudit a b r _ = true
  change audit a b r = true at ok
  simp only [boundedAudit, Bool.and_eq_true, decide_eq_true_eq, ok, true_and]
  omega

theorem necessary (obs : ∀ s t m, Singleton s t m → ∀ l, observe p s t m l = observe q s t m l) :
    Same p q := by
  obtain ⟨_, _, a, b, c, _⟩ := Bounded.necessary (p := p) (q := q) fun r hr => obs _ _ _
    (singleton_piece r hr)
  refine ⟨Residual.necessary ?_, a, b, c⟩
  intro s t m one
  rw [Bool.eq_iff_iff]
  constructor
  · intro h
    obtain ⟨l, ok⟩ := eventually h
    rw [obs _ _ _ one l] at ok
    exact (Bool.and_eq_true _ _ |>.mp ok).1
  · intro h
    obtain ⟨l, ok⟩ := eventually h
    rw [← obs _ _ _ one l] at ok
    exact (Bool.and_eq_true _ _ |>.mp ok).1

theorem full_abstraction (p q : Piece) :
    Same p q ↔ ∀ s t m l, observe p s t m l = observe q s t m l :=
  ⟨sufficient, fun h => necessary fun s t m _ => h s t m⟩

theorem singleton_separator (p q : Piece) (ne : ¬ Same p q) :
    ∃ s t m, Singleton s t m ∧ ∃ l, observe p s t m l ≠ observe q s t m l := by
  apply Classical.byContradiction
  intro none
  exact ne (necessary fun s t m h l => Classical.byContradiction fun e => none ⟨s,t,m,h,l,e⟩)

end Costs
end Merci.Correspondence.Residual

#print axioms Merci.Correspondence.Residual.reader_iff
#print axioms Merci.Correspondence.Residual.full_abstraction
#print axioms Merci.Correspondence.Residual.singleton_separator
#print axioms Merci.Correspondence.Residual.Costs.full_abstraction
#print axioms Merci.Correspondence.Residual.Costs.singleton_separator
