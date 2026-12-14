import Merci.Correspondence.Sound

/-!
# When can local audit results be linked?

For pieces already accepted by the unbounded model, `Piece.linked_iff` reduces
the Boolean audit of their concatenation to four disjointness checks. Each
piece contributes its source names, target names, nonempty external references
and the names moved by its map. A name moved by one piece must not be an
external reference of the other, even when their declaration sets are disjoint.

`Piece.full_abstraction` characterizes equality of these four sets by agreement
of every Boolean link result. `Piece.singleton_separator` shows that a single
declaration suffices to expose any difference. The final examples also show
why a coordinated rename may require checking the pieces together.

The model assumes complete, resolved encodings. The theorems do not address
resource limits, refusal coordinates, frontend resolution or Rust execution.
-/
namespace Merci.Correspondence
open List

abbrev Artifact := List Declaration

/-- References which the local audit necessarily left alone. -/
def Free (s : Artifact) (r : String) : Prop :=
  r ∉ names s ∧ ∃ d ∈ s, Atom.reference r ∈ d.atoms

/-- Every locally external name either resolves to a fixed point on linking,
or remains external on both sides. -/
def Stable (s S T : Artifact) (σ : String → String) : Prop :=
  ∀ r, Free s r →
    (r ∈ names S → σ r = r) ∧ (r ∉ names S → r ∉ names T)

@[simp] private theorem names_append (s t : Artifact) :
    names (s ++ t) = names s ++ names t := by simp [names]

private theorem nodup_of_formed {s : Artifact} (hs : wellFormed s) :
    (names s).Nodup := by
  simp only [wellFormed, Bool.and_eq_true, decide_eq_true_eq] at hs
  exact hs.2

private theorem formed_append {s t : Artifact}
    (hs : wellFormed s) (ht : wellFormed t) (h : (names (s ++ t)).Nodup) :
    wellFormed (s ++ t) := by
  simp only [wellFormed, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hs ht ⊢
  exact ⟨⟨by cases s <;> simp_all, by simp only [all_append, hs.1.2, ht.1.2, Bool.and_self]⟩, h⟩

private theorem denote_agrees {s : Artifact} {m M : List Rename}
    (nd : (m.map (·.source)).Nodup) (p : (m.map (·.source)).Perm (names s))
    (distinct : (M.map (·.source)).Nodup) (included : m ⊆ M) :
    ∀ r ∈ names s, denote M r = denote m r := by
  intro r hr
  obtain ⟨e, he, rfl⟩ := mem_map.mp (p.mem_iff.mpr hr)
  simp only [denote, lookup_of_mem distinct (included he), lookup_of_mem nd he]

private theorem extend {s t : Artifact} {m M : List Rename}
    (nd : (m.map (·.source)).Nodup) (p : (m.map (·.source)).Perm (names s))
    (h : Renaming s t (denote m))
    (distinct : (M.map (·.source)).Nodup) (included : m ⊆ M) :
    Renaming s t (denote M) := by
  have agree := denote_agrees nd p distinct included
  refine ⟨fun n hn => ?_, fun a ha b hb he => ?_, fun n hn => ?_,
    fun d hd => ?_, h.uncaptured⟩
  · rw [agree n hn]
    exact h.maps n hn
  · rw [agree a ha, agree b hb] at he
    exact h.injective a ha b hb he
  · obtain ⟨x, hx, he⟩ := h.surjective n hn
    exact ⟨x, hx, (agree x hx).trans he⟩
  · obtain ⟨c, hc, hn, hb⟩ := h.renames d hd
    refine ⟨c, hc, hn.trans (agree d.name (mem_map.mpr ⟨d, hd, rfl⟩)).symm, hb.trans ?_⟩
    apply map_congr_left
    intro a _
    cases a with
    | value _ => rfl
    | reference x =>
      by_cases hx : x ∈ names s
      · simp [renameAtom, hx, agree x hx]
      · simp [renameAtom, hx]

private theorem stable_of_link {s t S T : Artifact} {σ : String → String}
    (small : Renaming s t σ) (whole : Renaming S T σ)
    (ss : s ⊆ S) (tt : t ⊆ T) (unambiguous : (names T).Nodup) :
    Stable s S T σ := by
  rintro r ⟨outside, d, hd, hr⟩
  refine ⟨fun inside => ?_, whole.uncaptured d (ss hd) r hr⟩
  obtain ⟨c, hc, cn, cb⟩ := small.renames d hd
  obtain ⟨w, hw, wn, wb⟩ := whole.renames d (ss hd)
  have same : c = w := by
    have fc := find_of_mem unambiguous (tt hc)
    rw [cn, ← wn, find_of_mem unambiguous hw] at fc
    exact (Option.some.inj fc).symm
  subst w
  have hh := map_eq_map_iff.mp (wb.symm.trans cb) _ hr
  simpa [renameAtom, inside, outside] using hh

private theorem lift_body {s t S T : Artifact} {σ : String → String}
    (small : Renaming s t σ) (stable : Stable s S T σ)
    (ss : s ⊆ S) (tt : t ⊆ T) (d : Declaration) (hd : d ∈ s) :
    ∃ c ∈ T, c.name = σ d.name ∧ c.atoms = d.atoms.map (renameAtom (names S) σ) := by
  obtain ⟨c, hc, cn, cb⟩ := small.renames d hd
  refine ⟨c, tt hc, cn, cb.trans ?_⟩
  apply map_congr_left
  intro a ha
  cases a with
  | value _ => rfl
  | reference r =>
    by_cases hi : r ∈ names s
    · have hi' : r ∈ names S := map_subset (·.name) ss hi
      simp [renameAtom, hi, hi']
    · by_cases hi' : r ∈ names S
      · simp [renameAtom, hi, hi', (stable r ⟨hi, d, hd, ha⟩).1 hi']
      · simp [renameAtom, hi, hi']

private theorem link {a b x y : Artifact} {σ : String → String}
    (left : Renaming a x σ) (right : Renaming b y σ)
    (distinct : (names (x ++ y)).Nodup)
    (sa : Stable a (a ++ b) (x ++ y) σ) (sb : Stable b (a ++ b) (x ++ y) σ) :
    Renaming (a ++ b) (x ++ y) σ := by
  rw [names_append, nodup_append] at distinct
  have separate := distinct.2.2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    simp only [names_append, mem_append] at hn ⊢
    exact hn.imp (left.maps n) (right.maps n)
  · intro n hn m hm he
    simp only [names_append, mem_append] at hn hm
    rcases hn with hn | hn <;> rcases hm with hm | hm
    · exact left.injective n hn m hm he
    · exact absurd he (separate _ (left.maps n hn) _ (right.maps m hm))
    · exact absurd he.symm (separate _ (left.maps m hm) _ (right.maps n hn))
    · exact right.injective n hn m hm he
  · intro n hn
    simp only [names_append, mem_append] at hn ⊢
    rcases hn with hn | hn
    · obtain ⟨r, hr, he⟩ := left.surjective n hn
      exact ⟨r, .inl hr, he⟩
    · obtain ⟨r, hr, he⟩ := right.surjective n hn
      exact ⟨r, .inr hr, he⟩
  · intro d hd
    rcases mem_append.mp hd with hd | hd
    · exact lift_body left sa (subset_append_left ..) (subset_append_left ..) d hd
    · exact lift_body right sb (subset_append_right ..) (subset_append_right ..) d hd
  · intro d hd r hr ho
    rw [names_append, mem_append, not_or] at ho
    have out : r ∉ names (a ++ b) := by simpa using ho
    rcases mem_append.mp hd with hd | hd
    · exact (sa r ⟨ho.1, d, hd, hr⟩).2 out
    · exact (sb r ⟨ho.2, d, hd, hr⟩).2 out

/-- Without re-auditing local bodies, the only outstanding conditions are
distinct declarations on each side and the interfaces of the two pieces. -/
theorem audit_append_iff {a b x y : Artifact} {m n : List Rename}
    (left : audit a x m) (right : audit b y n) :
    audit (a ++ b) (x ++ y) (m ++ n) = true ↔
      (names (a ++ b)).Nodup ∧ (names (x ++ y)).Nodup ∧
      Stable a (a ++ b) (x ++ y) (denote (m ++ n)) ∧
      Stable b (a ++ b) (x ++ y) (denote (m ++ n)) := by
  obtain ⟨fa, fx, pa, ra⟩ := audit_iff.mp left
  obtain ⟨fb, fy, pb, rb⟩ := audit_iff.mp right
  have perm : ((m ++ n).map (·.source)).Perm (names (a ++ b)) := by
    simpa only [map_append, names_append] using pa.append pb
  have pieces (ds : (names (a ++ b)).Nodup) :
      Renaming a x (denote (m ++ n)) ∧ Renaming b y (denote (m ++ n)) := by
    have dm := perm.nodup_iff.mpr ds
    exact ⟨extend (pa.nodup_iff.mpr (nodup_of_formed fa)) pa ra dm (subset_append_left ..),
           extend (pb.nodup_iff.mpr (nodup_of_formed fb)) pb rb dm (subset_append_right ..)⟩
  constructor
  · intro h
    obtain ⟨fs, ft, _, whole⟩ := audit_iff.mp h
    have ds := nodup_of_formed fs
    have dt := nodup_of_formed ft
    obtain ⟨l, r⟩ := pieces ds
    exact ⟨ds, dt,
      stable_of_link l whole (subset_append_left ..) (subset_append_left ..) dt,
      stable_of_link r whole (subset_append_right ..) (subset_append_right ..) dt⟩
  · rintro ⟨ds, dt, sa, sb⟩
    obtain ⟨l, r⟩ := pieces ds
    exact audit_complete (formed_append fa fb ds) (formed_append fx fy dt) perm
      (link l r dt sa sb)

/-- A separately accepted piece. -/
structure Piece where
  src : Artifact
  tgt : Artifact
  ren : List Rename
  ok : audit src tgt ren

namespace Piece
variable (p q : Piece)

/-- Observe only success or refusal of the combined audit. -/
def linked := audit (p.src ++ q.src) (p.tgt ++ q.tgt) (p.ren ++ q.ren)
/-- Source declaration names. -/
def defines (r : String) := r ∈ names p.src
/-- Target declaration names. -/
def exportsName (r : String) := r ∈ names p.tgt
/-- Empty references cannot be bound by any valid declaration. -/
def importsName (r : String) := r ≠ "" ∧ Free p.src r
/-- Restrict to the domain because `denote` defaults to the identity. -/
def fixed (r : String) := defines p r ∧ denote p.ren r = r
/-- Both endpoints of a nonidentity rename are observable. -/
def moved (r : String) := (p.defines r ∨ p.exportsName r) ∧ ¬p.fixed r

private theorem valid_name {a : Artifact} (ha : wellFormed a) {r : String}
    (hr : r ∈ names a) : r ≠ "" := by
  obtain ⟨d, hd, rfl⟩ := mem_map.mp hr
  simp only [wellFormed, Bool.and_eq_true, all_eq_true, Bool.not_eq_true'] at ha
  intro e
  have h := (ha.1.2 d hd).1
  simp [e] at h

theorem defines_nonempty {r : String} (hr : p.defines r) : r ≠ "" :=
  valid_name (audit_iff.mp p.ok).1 hr

theorem exports_nonempty {r : String} (hr : p.exportsName r) : r ≠ "" :=
  valid_name (audit_iff.mp p.ok).2.1 hr

theorem free_outside {r : String} (hr : Free p.src r) : ¬ p.exportsName r := by
  obtain ⟨ext, d, hd, ha⟩ := hr
  exact (audit_sound p.ok).2.uncaptured d hd r ha ext

private theorem agree {M : List Rename} (nd : (M.map (·.source)).Nodup)
    (sub : p.ren ⊆ M) (r : String) (hr : p.defines r) :
    denote M r = denote p.ren r := by
  obtain ⟨hs, _, perm, _⟩ := audit_iff.mp p.ok
  exact denote_agrees (perm.nodup_iff.mpr (nodup_of_formed hs)) perm nd sub r hr

private theorem stable_iff {S T : Artifact} {M : List Rename}
    (ns : ∀ r, r ∈ names S ↔ p.defines r ∨ q.defines r)
    (nt : ∀ r, r ∈ names T ↔ p.exportsName r ∨ q.exportsName r)
    (nd : (M.map (·.source)).Nodup) (sub : q.ren ⊆ M) :
    Stable p.src S T (denote M) ↔ ∀ r, p.importsName r → ¬ q.moved r := by
  constructor
  · rintro h r ⟨_, fr⟩ ⟨dom, nf⟩
    have out := fr.1
    have ⟨fix, ext⟩ := h r fr
    by_cases hd : q.defines r
    · exact nf ⟨hd, (q.agree nd sub r hd).symm.trans (fix ((ns r).mpr (.inr hd)))⟩
    · have ho : r ∉ names S := fun i => (ns r).mp i |>.elim out hd
      exact ext ho ((nt r).mpr (.inr (dom.resolve_left hd)))
  · intro h r fr
    constructor
    · intro inside
      have hd := ((ns r).mp inside).resolve_left fr.1
      have ff : q.fixed r := by
        apply Classical.byContradiction
        intro hn
        exact h r ⟨q.defines_nonempty hd, fr⟩ ⟨.inl hd, hn⟩
      exact (q.agree nd sub r hd).trans ff.2
    · intro outside inside
      have ht := ((nt r).mp inside).resolve_left (p.free_outside fr)
      exact h r ⟨q.exports_nonempty ht, fr⟩ ⟨.inr ht, fun f => outside ((ns r).mpr (.inr f.1))⟩

private theorem distinct_iff {a b : Artifact} (ha : wellFormed a) (hb : wellFormed b) :
    (names (a ++ b)).Nodup ↔ ∀ r, r ∈ names a → r ∉ names b := by
  rw [names_append, nodup_append, ← disjoint_iff_ne, disjoint_left]
  exact ⟨fun h r hr => h.2.2 hr, fun h => ⟨nodup_of_formed ha, nodup_of_formed hb, fun {r} => h r⟩⟩

/-- Linking only needs four name sets from each side. -/
theorem linked_iff :
    p.linked q = true ↔
      (∀ r, p.defines r → ¬ q.defines r) ∧
      (∀ r, p.exportsName r → ¬ q.exportsName r) ∧
      (∀ r, p.importsName r → ¬ q.moved r) ∧
      (∀ r, q.importsName r → ¬ p.moved r) := by
  have ⟨fa, fx, pa, _⟩ := audit_iff.mp p.ok
  have ⟨fb, fy, pb, _⟩ := audit_iff.mp q.ok
  have d := distinct_iff fa fb
  have e := distinct_iff fx fy
  have perm : ((p.ren ++ q.ren).map (·.source)).Perm (names (p.src ++ q.src)) := by
    simpa only [map_append, names_append] using pa.append pb
  unfold linked
  rw [audit_append_iff p.ok q.ok]
  by_cases ds : (names (p.src ++ q.src)).Nodup
  · have nd := perm.nodup_iff.mpr ds
    rw [stable_iff p q (by simp [defines]) (by simp [exportsName]) nd (subset_append_right ..),
        stable_iff q p (by simp [defines, or_comm]) (by simp [exportsName, or_comm]) nd
          (subset_append_left ..), d, e]
    rfl
  · exact ⟨fun h => absurd h.1 ds, fun h => absurd (d.mpr h.1) ds⟩

/-- The four observable sets. -/
def Same (p q : Piece) :=
  (∀ r, p.defines r ↔ q.defines r) ∧
  (∀ r, p.exportsName r ↔ q.exportsName r) ∧
  (∀ r, p.importsName r ↔ q.importsName r) ∧
  (∀ r, p.moved r ↔ q.moved r)

theorem same_suffices (h : Same p q) (c : Piece) : p.linked c = q.linked c := by
  rw [Bool.eq_iff_iff, linked_iff, linked_iff]
  simp only [h.1, h.2.1, h.2.2.1, h.2.2.2]

private def probe (s t : String) (hs : s ≠ "") (ht : t ≠ "") : Piece where
  src := [⟨s, [.value ""]⟩]
  tgt := [⟨t, [.value ""]⟩]
  ren := [⟨s, t⟩]
  ok := by
    simp [audit, wellFormed, names, bodiesCorrespond, lookup_cons, find_cons, corresponds,
      hs, ht]

private def reader (d r : String) (hd : d ≠ "") (ne : r ≠ d) : Piece where
  src := [⟨d, [.reference r]⟩]
  tgt := [⟨d, [.reference r]⟩]
  ren := [⟨d, d⟩]
  ok := by
    simp [audit, wellFormed, names, bodiesCorrespond, lookup_cons, find_cons, corresponds,
      hd, ne]

private theorem probe_iff (s t : String) (hs : s ≠ "") (ht : t ≠ "") :
    p.linked (probe s t hs ht) = true ↔
      ¬ p.defines s ∧ ¬ p.exportsName t ∧
      (s ≠ t → ¬ p.importsName s ∧ ¬ p.importsName t) := by
  have moved_probe (r : String) : (probe s t hs ht).moved r ↔ (r = s ∨ r = t) ∧ s ≠ t := by
    by_cases eq : r = s
    · subst r
      simp [probe, moved, defines, fixed, exportsName, names, denote, lookup_cons, eq_comm]
    · simp [probe, moved, defines, fixed, exportsName, names, eq]
      grind
  rw [linked_iff]
  simp only [moved_probe]
  simp [probe, defines, exportsName, names, importsName, Free]
  grind

private theorem reader_iff (d r : String) (hd : d ≠ "") (ne : r ≠ d) (hr : r ≠ "") :
    p.linked (reader d r hd ne) = true ↔
      ¬ p.defines d ∧ ¬ p.exportsName d ∧ ¬ p.moved r := by
  have stationary (a : String) : ¬ (reader d r hd ne).moved a := by
    by_cases h : a = d
    · subst a
      simp [reader, moved, defines, fixed, exportsName, names, denote, lookup_cons]
    · simp [reader, moved, defines, fixed, exportsName, names, h]
  rw [linked_iff]
  simp only [stationary]
  simp [reader, defines, exportsName, names, importsName, Free]
  intro _ _
  exact ⟨fun h => h _ hr ne rfl, fun h _ _ _ e => e.symm ▸ h⟩

private def inventory (p : Piece) : List String :=
  names p.src ++ names p.tgt ++ p.src.flatMap (fun d => d.atoms.map (fun
    | .value _ => ""
    | .reference r => r))

private def Fresh (p : Piece) (z : String) :=
  ¬ p.defines z ∧ ¬ p.exportsName z ∧ ¬ p.importsName z

private theorem fresh_of_out {z : String} (hz : z ∉ inventory p) : p.Fresh z := by
  refine ⟨fun h => hz (mem_append_left _ (mem_append_left _ h)),
    fun h => hz (mem_append_left _ (mem_append_right _ h)), ?_⟩
  rintro ⟨_, _, d, hd, hr⟩
  exact hz (mem_append_right _ (mem_flatMap.mpr ⟨d, hd, mem_map.mpr ⟨_, hr, rfl⟩⟩))

private theorem new_name (l : List String) : ∃ z : String, z ∉ l := by
  let bound (l : List String) := l.foldr (fun s n => max s.length n) 0
  have large (xs : List String) (r : String) (hr : r ∈ xs) : r.length ≤ bound xs := by
    induction xs with
    | nil => simp at hr
    | cons a xs ih =>
      change r.length ≤ max a.length (bound xs)
      rcases mem_cons.mp hr with rfl | e
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih e) (Nat.le_max_right _ _)
  refine ⟨String.ofList (replicate (bound l + 1) 'a'), fun hz => ?_⟩
  have contra := large l _ hz
  simp at contra
  exact Nat.not_succ_le_self _ contra

private theorem fresh_pair (r : String) :
    ∃ z : String, z ≠ "" ∧ r ≠ z ∧ p.Fresh z ∧ q.Fresh z := by
  obtain ⟨z, hz⟩ := new_name ("" :: r :: (p.inventory ++ q.inventory))
  simp only [mem_cons, mem_append, not_or] at hz
  exact ⟨z, hz.1, Ne.symm hz.2.1, p.fresh_of_out hz.2.2.1, q.fresh_of_out hz.2.2.2⟩

private theorem recover {d t i d' t' i' : Prop}
    (a : i → ¬d ∧ ¬t) (b : i' → ¬d' ∧ ¬t')
    (both : (¬d ∧ ¬t) ↔ (¬d' ∧ ¬t'))
    (orig : (¬d ∧ ¬i) ↔ (¬d' ∧ ¬i'))
    (dest : (¬t ∧ ¬i) ↔ (¬t' ∧ ¬i')) :
    (d ↔ d') ∧ (t ↔ t') ∧ (i ↔ i') := by
  grind

/-- For each name r and fresh z, try three singleton maps (r → r, r → z,
z → r) and a fourth singleton declaration z → z that refers to r. These
experiments recover the entire observable summary at r. -/
private theorem nonempty_obs (r : String) (nr : r ≠ "")
    (obs : ∀ c : Piece, c.src.length = 1 → p.linked c = q.linked c) :
    (p.defines r ↔ q.defines r) ∧ (p.exportsName r ↔ q.exportsName r) ∧
    (p.importsName r ↔ q.importsName r) ∧ (p.moved r ↔ q.moved r) := by
  obtain ⟨z, nz, rz, hp, hq⟩ := fresh_pair p q r
  have both := Bool.eq_iff_iff.mp (obs (probe r r nr nr) rfl)
  have src := Bool.eq_iff_iff.mp (obs (probe r z nr nz) rfl)
  have tgt := Bool.eq_iff_iff.mp (obs (probe z r nz nr) rfl)
  have rd := Bool.eq_iff_iff.mp (obs (reader z r nz rz) rfl)
  simp only [probe_iff] at both src tgt
  simp only [reader_iff _ _ _ _ _ nr] at rd
  simp [rz, Ne.symm rz, hp.1, hp.2.1, hp.2.2, hq.1, hq.2.1, hq.2.2] at both src tgt rd
  have res := recover (d := p.defines r) (t := p.exportsName r) (i := p.importsName r)
      (d' := q.defines r) (t' := q.exportsName r) (i' := q.importsName r)
      (fun h => ⟨h.2.1, p.free_outside h.2⟩)
      (fun h => ⟨h.2.1, q.free_outside h.2⟩) both src tgt
  exact ⟨res.1, res.2.1, res.2.2, by simpa using not_congr rd⟩

private theorem empty_obs (p : Piece) :
    ¬ p.defines "" ∧ ¬ p.exportsName "" ∧ ¬ p.importsName "" ∧ ¬ p.moved "" := by
  have noD : ¬ p.defines "" := fun h => p.defines_nonempty h rfl
  have noE : ¬ p.exportsName "" := fun h => p.exports_nonempty h rfl
  exact ⟨noD, noE, fun h => h.1 rfl, fun h => h.1.elim noD noE⟩

/-- One-declaration experiments distinguish any two distinct summaries. -/
theorem singleton_complete
    (obs : ∀ c : Piece, c.src.length = 1 → p.linked c = q.linked c) : Same p q := by
  have hr (r : String) :
      (p.defines r ↔ q.defines r) ∧ (p.exportsName r ↔ q.exportsName r) ∧
      (p.importsName r ↔ q.importsName r) ∧ (p.moved r ↔ q.moved r) := by
    by_cases nr : r = ""
    · subst r
      obtain ⟨a, b, c, d⟩ := empty_obs p
      obtain ⟨e, f, g, h⟩ := empty_obs q
      simp only [a, b, c, d, e, f, g, h, iff_self, and_self]
    · exact nonempty_obs p q r nr obs
  exact ⟨fun r => (hr r).1, fun r => (hr r).2.1,
         fun r => (hr r).2.2.1, fun r => (hr r).2.2.2⟩

/-- Exact observational quotient for the Boolean result of linking against any
separately accepted right context in the unbounded model. -/
theorem full_abstraction :
    Same p q ↔ ∀ c : Piece, p.linked c = q.linked c :=
  ⟨same_suffices p q, fun h => singleton_complete p q (fun c _ => h c)⟩

/-- If any observable set differs, there is a separating singleton context. -/
theorem singleton_separator (different : ¬ Same p q) :
    ∃ c : Piece, c.src.length = 1 ∧ p.linked c ≠ q.linked c := by
  apply Classical.byContradiction
  intro h
  apply different
  exact singleton_complete p q (fun c hc =>
    Classical.byContradiction fun ne => h ⟨c, hc, ne⟩)

end Piece
end Merci.Correspondence
#print axioms Merci.Correspondence.Piece.linked_iff
#print axioms Merci.Correspondence.Piece.full_abstraction
#print axioms Merci.Correspondence.Piece.singleton_separator

namespace Merci.Correspondence.CompositionTests
open Merci.Correspondence
private def client (r : String) : Artifact := [⟨"client", [.reference r]⟩]
private def provider (r : String) : Artifact := [⟨r, [.value "unit"]⟩]
private def keepClient : List Rename := [⟨"client", "client"⟩]
private def moveProvider : List Rename := [⟨"old", "new"⟩]

/-- Each piece passes. Together they can redirect or capture. -/
theorem separate :
    audit (client "old") (client "old") keepClient = true ∧
    audit (client "new") (client "new") keepClient = true ∧
    audit (provider "old") (provider "new") moveProvider = true := by decide

/-- An unchanged reference to the old provider became stale on linking. -/
theorem redirect :
    audit (client "old" ++ provider "old") (client "old" ++ provider "new")
      (keepClient ++ moveProvider) = false := by decide

/-- An unchanged external reference is captured by the renamed provider. -/
theorem capture :
    audit (client "new" ++ provider "old") (client "new" ++ provider "new")
      (keepClient ++ moveProvider) = false := by decide

/-- Conversely a coordinated edit passes jointly, but fails in isolation. -/
theorem coordinated :
    audit (client "old") (client "new") keepClient = false ∧
    audit (client "old" ++ provider "old") (client "new" ++ provider "new")
      (keepClient ++ moveProvider) = true := by decide
end Merci.Correspondence.CompositionTests
#print axioms Merci.Correspondence.CompositionTests.separate
#print axioms Merci.Correspondence.CompositionTests.redirect
#print axioms Merci.Correspondence.CompositionTests.capture
#print axioms Merci.Correspondence.CompositionTests.coordinated
