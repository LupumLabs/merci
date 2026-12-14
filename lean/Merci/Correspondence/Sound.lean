import Merci.Correspondence.Audit

/-!
# The audit accepts exactly the renamings

`audit_iff`: the audit accepts exactly when both artifacts are well formed,
the map lists each source name once, and the map denotes a renaming: a
bijection of names under which every body is renamed and no external
reference is captured.
-/

namespace Merci.Correspondence

open List

/-! ## Lists -/

private theorem inj_of_nodup_map {α β : Type} {f : α → β} :
    ∀ {l : List α}, (l.map f).Nodup → ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y
  | [], _, x, hx, _, _, _ => by simp at hx
  | a :: l, h, x, hx, y, hy, hxy => by
    simp only [map_cons, nodup_cons, mem_map, not_exists, not_and] at h
    simp only [mem_cons] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · rfl
    · exact absurd hxy.symm (h.1 y hy)
    · exact absurd hxy (h.1 x hx)
    · exact inj_of_nodup_map h.2 x hx y hy hxy

private theorem nodup_map_of_inj {α β : Type} {f : α → β} :
    ∀ {l : List α}, l.Nodup → (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → (l.map f).Nodup
  | [], _, _ => by simp
  | a :: l, d, H => by
    rw [nodup_cons] at d
    simp only [map_cons, nodup_cons, mem_map, not_exists, not_and]
    refine ⟨fun x hx hfx => d.1 ?_, nodup_map_of_inj d.2 fun x hx y hy => H x (by simp [hx]) y (by simp [hy])⟩
    exact (H x (by simp [hx]) a (by simp) hfx) ▸ hx

/-- A duplicate-free sublist of the right length is a permutation. -/
private theorem perm_of_nodup_subset {α : Type} {l₁ l₂ : List α} (d : l₁.Nodup) (s : l₁ ⊆ l₂)
    (n : l₂.length ≤ l₁.length) : l₁.Perm l₂ :=
  (subperm_of_subset d s).perm_of_length_le n

/-! ## Maps and lookups -/

theorem lookup_cons (x : Rename) (xs : List Rename) (n : String) :
    lookup (x :: xs) n = if x.source = n then some x.target else lookup xs n := by
  unfold lookup
  rw [find?_cons]
  by_cases h : x.source = n
  · simp [h]
  · have hb : (x.source == n) = false := by simpa using h
    simp [h, hb]

theorem lookup_eq_some {map : List Rename} {n t : String} (h : lookup map n = some t) :
    ∃ r ∈ map, r.source = n ∧ r.target = t := by
  induction map with
  | nil => simp [lookup] at h
  | cons x xs ih =>
    rw [lookup_cons] at h
    split at h
    · exact ⟨x, mem_cons_self, by assumption, by simpa using h⟩
    · have ⟨r, mem, hs, ht⟩ := ih h
      exact ⟨r, mem_cons_of_mem _ mem, hs, ht⟩

theorem lookup_of_mem {map : List Rename} (nodup : (map.map (·.source)).Nodup) {r : Rename}
    (h : r ∈ map) : lookup map r.source = some r.target := by
  induction map with
  | nil => simp at h
  | cons x xs ih =>
    simp only [map_cons, nodup_cons, mem_map, not_exists, not_and] at nodup
    rw [lookup_cons]
    rcases mem_cons.mp h with rfl | h
    · simp
    · have : x.source ≠ r.source := fun same => nodup.1 r h same.symm
      simp [this, ih nodup.2 h]

theorem find_cons (x : Declaration) (xs : List Declaration) (n : String) :
    find (x :: xs) n = if x.name = n then some x else find xs n := by
  unfold find
  rw [find?_cons]
  by_cases h : x.name = n
  · simp [h]
  · have hb : (x.name == n) = false := by simpa using h
    simp [h, hb]

theorem find_eq_some {artifact : List Declaration} {n : String} {c : Declaration}
    (h : find artifact n = some c) : c ∈ artifact ∧ c.name = n :=
  ⟨mem_of_find?_eq_some h, by simpa using find?_some h⟩

theorem find_of_mem {artifact : List Declaration} (nodup : (names artifact).Nodup)
    {c : Declaration} (h : c ∈ artifact) : find artifact c.name = some c := by
  induction artifact with
  | nil => simp at h
  | cons x xs ih =>
    simp only [names, map_cons, nodup_cons, mem_map, not_exists, not_and] at nodup
    rw [find_cons]
    rcases mem_cons.mp h with rfl | h
    · simp
    · have : x.name ≠ c.name := fun same => nodup.1 c h same.symm
      simp [this, ih nodup.2 h]

/-! ## Atoms -/

theorem corresponds_sound {source target : List String} {map : List Rename} {a b : Atom}
    (h : corresponds source target map a b = true) :
    b = renameAtom source (denote map) a ∧
      ∀ r, a = .reference r → r ∉ source → r ∉ target := by
  cases a with
  | value x =>
    cases b with
    | value y => simp_all [corresponds, renameAtom]
    | reference y => simp [corresponds] at h
  | reference x =>
    cases b with
    | value y => simp [corresponds] at h
    | reference y =>
      by_cases hx : x ∈ source
      · simp only [corresponds, hx, if_true, beq_iff_eq] at h
        simp [renameAtom, hx, denote, h]
      · simp only [corresponds, hx, if_false, Bool.and_eq_true, beq_iff_eq,
          Bool.not_eq_true', decide_eq_false_iff_not] at h
        obtain ⟨rfl, out⟩ := h
        simp [renameAtom, hx, out]

theorem corresponds_complete {source target : List String} {map : List Rename} {a : Atom}
    (inside : ∀ r ∈ source, lookup map r = some (denote map r))
    (external : ∀ r, a = .reference r → r ∉ source → r ∉ target) :
    corresponds source target map a (renameAtom source (denote map) a) = true := by
  cases a with
  | value x => simp [corresponds, renameAtom]
  | reference x =>
    by_cases hx : x ∈ source
    · simp [corresponds, renameAtom, hx, inside x hx]
    · simp [corresponds, renameAtom, hx, external x rfl hx]

theorem zip_corresponds {source target : List String} {map : List Rename} :
    ∀ {as bs : List Atom}, as.length = bs.length →
      ((as.zip bs).all fun (a, b) => corresponds source target map a b) = true →
      bs = as.map (renameAtom source (denote map)) ∧
        ∀ r, Atom.reference r ∈ as → r ∉ source → r ∉ target
  | [], [], _, _ => by simp
  | [], _ :: _, len, _ => by simp at len
  | _ :: _, [], len, _ => by simp at len
  | a :: as, b :: bs, len, h => by
    simp only [zip_cons_cons, all_cons, Bool.and_eq_true] at h
    have ⟨head, out⟩ := corresponds_sound h.1
    have ⟨tail, outs⟩ := zip_corresponds (by simpa using len) h.2
    refine ⟨by simp [head, tail], fun r mem notin => ?_⟩
    rcases mem_cons.mp mem with same | mem
    · exact out r same.symm notin
    · exact outs r mem notin

theorem zip_map_corresponds {source target : List String} {map : List Rename}
    {f : Atom → Atom} {as : List Atom}
    (h : ∀ a ∈ as, corresponds source target map a (f a) = true) :
    ((as.zip (as.map f)).all fun (a, b) => corresponds source target map a b) = true := by
  induction as with
  | nil => simp
  | cons a as ih =>
    simp only [map_cons, zip_cons_cons, all_cons, Bool.and_eq_true]
    exact ⟨h a mem_cons_self, ih fun x hx => h x (mem_cons_of_mem _ hx)⟩

/-! ## Acceptance -/

/-- The conjuncts of `audit`, named. -/
private structure Accepted (source target : List Declaration) (map : List Rename) : Prop where
  source_formed : wellFormed source = true
  target_formed : wellFormed target = true
  lengths : source.length = target.length
  map_length : source.length = map.length
  entries : ∀ r ∈ map, r.source ∈ names source ∧ r.target ∈ names target
  sources : (map.map (·.source)).Nodup
  targets : (map.map (·.target)).Nodup
  bodies : bodiesCorrespond source target map = true

private theorem accepted {source target : List Declaration} {map : List Rename}
    (h : audit source target map = true) : Accepted source target map := by
  simp only [audit, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, all_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨s, t⟩, l⟩, m⟩, e⟩, ns⟩, nt⟩, b⟩ := h
  exact ⟨s, t, l, m, fun r hr => ⟨(e r hr).1.2, (e r hr).2⟩, ns, nt, b⟩

private theorem nodup_names {artifact : List Declaration} (h : wellFormed artifact = true) :
    (names artifact).Nodup := by
  simp only [wellFormed, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

private theorem names_nonempty {artifact : List Declaration} (h : wellFormed artifact = true)
    {n : String} (mem : n ∈ names artifact) : n.isEmpty = false := by
  simp only [wellFormed, Bool.and_eq_true, all_eq_true, Bool.not_eq_true'] at h
  obtain ⟨d, hd, rfl⟩ := mem_map.mp mem
  exact (h.1.2 d hd).1

theorem audit_sound {source target : List Declaration} {map : List Rename}
    (h : audit source target map = true) :
    (map.map (·.source)).Perm (names source) ∧ Renaming source target (denote map) := by
  have a := accepted h
  have sourcePerm : (map.map (·.source)).Perm (names source) :=
    perm_of_nodup_subset a.sources
      (fun n hn => by obtain ⟨r, hr, rfl⟩ := mem_map.mp hn; exact (a.entries r hr).1)
      (by simp [names, a.map_length])
  have targetPerm : (map.map (·.target)).Perm (names target) :=
    perm_of_nodup_subset a.targets
      (fun n hn => by obtain ⟨r, hr, rfl⟩ := mem_map.mp hn; exact (a.entries r hr).2)
      (by simp [names, ← a.lengths, a.map_length])
  have denote_entry : ∀ r ∈ map, denote map r.source = r.target := fun r hr => by
    simp [denote, lookup_of_mem a.sources hr]
  have entry_of_source : ∀ n ∈ names source, ∃ r ∈ map, r.source = n := fun n hn => by
    obtain ⟨r, hr, rfl⟩ := mem_map.mp (sourcePerm.mem_iff.mpr hn)
    exact ⟨r, hr, rfl⟩
  refine ⟨sourcePerm, ⟨?maps, ?injective, ?surjective, ?renames, ?uncaptured⟩⟩
  · intro n hn
    obtain ⟨r, hr, rfl⟩ := entry_of_source n hn
    exact denote_entry r hr ▸ (a.entries r hr).2
  · intro x hx y hy same
    obtain ⟨r, hr, rfl⟩ := entry_of_source x hx
    obtain ⟨q, hq, rfl⟩ := entry_of_source y hy
    rw [denote_entry r hr, denote_entry q hq] at same
    rw [inj_of_nodup_map a.targets r hr q hq same]
  · intro m hm
    obtain ⟨r, hr, rfl⟩ := mem_map.mp (targetPerm.mem_iff.mpr hm)
    exact ⟨r.source, (a.entries r hr).1, denote_entry r hr⟩
  all_goals
    have bodies := a.bodies
    simp only [bodiesCorrespond, all_eq_true] at bodies
  · intro d hd
    have body := bodies d hd
    split at body
    · rename_i c found
      cases hl : lookup map d.name with
      | none => simp [hl] at found
      | some t =>
        simp only [hl, Option.bind_some] at found
        have ⟨mem, name⟩ := find_eq_some found
        simp only [Bool.and_eq_true, beq_iff_eq] at body
        refine ⟨c, mem, by simp [name, denote, hl], (zip_corresponds body.1 body.2).1⟩
    · simp at body
  · intro d hd r mem notin
    have body := bodies d hd
    split at body
    · simp only [Bool.and_eq_true, beq_iff_eq] at body
      exact (zip_corresponds body.1 body.2).2 r mem notin
    · simp at body

theorem audit_complete {source target : List Declaration} {map : List Rename}
    (hs : wellFormed source = true) (ht : wellFormed target = true)
    (sources : (map.map (·.source)).Perm (names source))
    (hren : Renaming source target (denote map)) :
    audit source target map = true := by
  have sourcesNodup : (map.map (·.source)).Nodup := sources.nodup_iff.mpr (nodup_names hs)
  have entry : ∀ r ∈ map, denote map r.source = r.target := fun r hr => by
    simp [denote, lookup_of_mem sourcesNodup hr]
  have inside : ∀ n ∈ names source, lookup map n = some (denote map n) := fun n hn => by
    obtain ⟨r, hr, rfl⟩ := mem_map.mp (sources.mem_iff.mpr hn)
    rw [lookup_of_mem sourcesNodup hr, entry r hr]
  have imageNodup : ((names source).map (denote map)).Nodup :=
    nodup_map_of_inj (nodup_names hs) hren.injective
  have imagePerm : ((names source).map (denote map)).Perm (names target) := by
    refine perm_of_nodup_subset imageNodup
      (fun m hm => by obtain ⟨n, hn, rfl⟩ := mem_map.mp hm; exact hren.maps n hn) ?_
    have : ((names target)).Perm ((names source).map (denote map)) :=
      perm_of_nodup_subset (nodup_names ht)
        (fun m hm => by
          obtain ⟨n, hn, rfl⟩ := hren.surjective m hm
          exact mem_map.mpr ⟨n, hn, rfl⟩)
        (by
          refine (subperm_of_subset imageNodup fun m hm => ?_).length_le
          obtain ⟨n, hn, rfl⟩ := mem_map.mp hm
          exact hren.maps n hn)
    exact Nat.le_of_eq this.length_eq
  have targets : map.map (·.target) = (map.map (·.source)).map (denote map) := by
    rw [map_map]
    exact map_congr_left fun r hr => (entry r hr).symm
  simp only [audit, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, all_eq_true,
    Bool.not_eq_true']
  refine ⟨⟨⟨⟨⟨⟨⟨hs, ht⟩, ?_⟩, ?_⟩, ?_⟩, sourcesNodup⟩, ?_⟩, ?_⟩
  · have := imagePerm.length_eq
    simpa [names] using this
  · have := sources.length_eq
    simpa [names] using this.symm
  · intro r hr
    have hsrc : r.source ∈ names source := sources.mem_iff.mp (mem_map.mpr ⟨r, hr, rfl⟩)
    have htgt : r.target ∈ names target := entry r hr ▸ hren.maps _ hsrc
    exact ⟨⟨⟨names_nonempty hs hsrc, names_nonempty ht htgt⟩, hsrc⟩, htgt⟩
  · rw [targets]
    exact nodup_map_of_inj sourcesNodup fun x hx y hy =>
      hren.injective x (sources.mem_iff.mp hx) y (sources.mem_iff.mp hy)
  · simp only [bodiesCorrespond, all_eq_true]
    intro d hd
    have named : d.name ∈ names source := mem_map.mpr ⟨d, hd, rfl⟩
    obtain ⟨c, hc, cname, catoms⟩ := hren.renames d hd
    have found : (lookup map d.name).bind (find target) = some c := by
      rw [inside d.name named, Option.bind_some, ← cname, find_of_mem (nodup_names ht) hc]
    simp only [found, catoms, length_map, beq_self_eq_true, Bool.true_and]
    exact zip_map_corresponds fun x hx =>
      corresponds_complete inside fun r same notin =>
        hren.uncaptured d hd r (same ▸ hx) notin

/-- The audit accepts exactly the renamings of well-formed artifacts whose
map lists each source name once. -/
theorem audit_iff {source target : List Declaration} {map : List Rename} :
    audit source target map = true ↔
      wellFormed source = true ∧ wellFormed target = true ∧
        (map.map (·.source)).Perm (names source) ∧ Renaming source target (denote map) := by
  constructor
  · intro h
    have ⟨perm, hren⟩ := audit_sound h
    have a := accepted h
    exact ⟨a.source_formed, a.target_formed, perm, hren⟩
  · rintro ⟨hs, ht, sources, hren⟩
    exact audit_complete hs ht sources hren

end Merci.Correspondence
