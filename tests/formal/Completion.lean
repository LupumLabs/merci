import Obligations

/-!
# Completing an open summary

`completion_iff` quantifies over three arbitrary suffix lists, including
the empty lists. The observation is the unbounded Boolean audit.

`forced` shows that every successful suffix must include all changed
pending pairs. An unchanged pair constrains both endpoints, even when
`witness` leaves the reference external.
-/
namespace Merci.Correspondence.Completion
open List Obligations

/-- Local conditions on the full pending list, including identities.
A changed pair needs two legal declaration names. -/
def feasible (s : Summary) : Prop :=
  (∀ r ∈ s.pending, r.target ∉ s.ren.map Rename.target ∧
    (r.source ≠ r.target → r.source ≠ "" ∧ r.target ≠ "")) ∧
  (∀ a ∈ s.pending, ∀ b ∈ s.pending, a.source = b.source ↔ a.target = b.target)

instance (s : Summary) : Decidable (feasible s) := by
  unfold feasible
  infer_instance

/-- One occurrence of each changed pair, in order of first use. -/
def required (s : Summary) : List Rename :=
  (s.pending.filter (fun r => r.source != r.target)).eraseDups

/-- Use a single empty value for each new declaration. -/
def providers (m : List Rename) (key : Rename → String) : Artifact :=
  m.map fun r => ⟨key r, [.value ""]⟩

variable {p : Block} {s : Summary} {src tgt : Artifact} {ren : List Rename}

theorem mem_required {r : Rename} :
    r ∈ required s ↔ r ∈ s.pending ∧ r.source ≠ r.target := by
  simp [required]

private theorem dedup (rs : List Rename) : rs.eraseDups.Nodup := by
  cases rs with
  | nil => simp
  | cons r rs =>
    rw [eraseDups_cons, nodup_cons]
    exact ⟨by simp, dedup _⟩
termination_by rs.length
decreasing_by exact Nat.lt_succ_of_le (length_filter_le ..)

theorem required_nodup (s : Summary) : (required s).Nodup := dedup _

/-- Cancel the local coverage from the whole. No assumptions about the
suffix, including its order or nonemptiness, are needed. -/
theorem coverage (ok : audit (p.src ++ src) (p.tgt ++ tgt) (p.ren ++ ren) = true) :
    (ren.map Rename.source).Perm (names src) ∧ (ren.map Rename.target).Perm (names tgt) := by
  have hs := (audit_sound ok).1
  simp only [audit, Bool.and_eq_true, beq_iff_eq, all_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, len⟩, size⟩, entries⟩, _⟩, nd⟩, _⟩ := ok
  have ht : ((p.ren ++ ren).map Rename.target).Perm (names (p.tgt ++ tgt)) := by
    apply (subperm_of_subset nd ?_).perm_of_length_le
    · simpa only [names, length_map] using Nat.le_of_eq (len.symm.trans size)
    · intro n hn
      obtain ⟨r, hr, rfl⟩ := mem_map.mp hn
      exact (entries r hr).2
  simp only [names, map_append] at hs ht
  exact ⟨(perm_append_left_iff _).mp ((p.sources.symm.append_right _).trans hs),
    (perm_append_left_iff _).mp ((p.targets.symm.append_right _).trans ht)⟩

private theorem eq_of_fields {a b : Rename} (hs : a.source = b.source) (ht : a.target = b.target) :
    a = b := by
  cases a
  cases b
  exact (Rename.mk.injEq ..).mpr ⟨hs, ht⟩

/-- A known reference must be a map entry. The alternative is a literal
identity whose name is free on both sides. -/
private theorem accepts_iff {m : List Rename} (nd : (m.map Rename.source).Nodup) (r : Rename) :
    Prefix.accepts m r = true ↔ r ∈ m ∨
      (r.source = r.target ∧ r.source ∉ m.map Rename.source ∧ r.target ∉ m.map Rename.target) := by
  by_cases known : r.source ∈ m.map Rename.source
  · simp [Prefix.accepts, corresponds, known]
    constructor
    · intro ok
      obtain ⟨e, he, a, b⟩ := lookup_eq_some ok
      exact eq_of_fields a b ▸ he
    · exact lookup_of_mem nd
  · have out : r ∉ m := fun hr => known (mem_map_of_mem hr)
    simp [Prefix.accepts, corresponds, known, out]

private theorem fresh (h : summarize p = some s) {r : Rename} (hr : r ∈ s.pending) :
    r.source ∉ s.ren.map Rename.source := by
  rw [(summary_spec h).1, p.sources.mem_iff]
  exact (((summary_spec h).2 r).mp hr).1

/-- A nonempty successful suffix can be prepared as a block in its own
right. The empty suffix contributes the identity for linking. -/
private theorem pending_pass (h : summarize p = some s)
    (ok : audit (p.src ++ src) (p.tgt ++ tgt) (p.ren ++ ren) = true) :
    ((s.ren ++ ren).map Rename.source).Nodup ∧ ((s.ren ++ ren).map Rename.target).Nodup ∧
      ∀ r ∈ s.pending, Prefix.accepts (s.ren ++ ren) r = true := by
  obtain ⟨hs, ht⟩ := coverage ok
  have linked : ∃ rs, close (link (some s) (some ⟨ren, rs⟩)) = true := by
    by_cases empty : src = []
    · subst src
      have noRen : ren = [] := map_eq_nil_iff.mp hs.eq_nil
      subst ren
      have noTgt : tgt = [] := map_eq_nil_iff.mp ht.nil_eq.symm
      subst tgt
      refine ⟨[], ?_⟩
      rw [← h, link_empty, close_summarize]
      simpa using ok
    · let q : Block := ⟨src, tgt, ren, empty, hs, ht⟩
      change audit (p.append q).src (p.append q).tgt (p.append q).ren = true at ok
      rw [← close_summarize, ← summarize_append, h] at ok
      cases k : summarize q with
      | none => simp [k, link, close] at ok
      | some t =>
        rw [k] at ok
        refine ⟨t.pending, ?_⟩
        change close (link (some s) (some ⟨q.ren, t.pending⟩)) = true
        rw [← (summary_spec k).1]
        exact ok
  obtain ⟨rs, linked⟩ := linked
  obtain ⟨ds, dt, pass⟩ := (close_link_iff ..).mp linked
  exact ⟨ds, dt, fun r hr => pass r (mem_append_left rs hr)⟩

private theorem restrictions (h : summarize p = some s)
    (ok : audit (p.src ++ src) (p.tgt ++ tgt) (p.ren ++ ren) = true) :
    feasible s ∧ required s ⊆ ren := by
  obtain ⟨ds, dt, pass⟩ := pending_pass h ok
  have demand (r : Rename) (hr : r ∈ s.pending) :
      r.target ∉ s.ren.map Rename.target ∧ (r.source ≠ r.target → r ∈ ren) := by
    rcases (accepts_iff ds r).mp (pass r hr) with inside | ⟨same, _, out⟩
    · have mem := (mem_append.mp inside).resolve_left (fun e => fresh h hr (mem_map_of_mem e))
      rw [map_append, nodup_append] at dt
      exact ⟨fun old => dt.2.2 _ old _ (mem_map_of_mem mem) rfl, fun _ => mem⟩
    · rw [map_append, mem_append] at out
      exact ⟨fun old => out (.inl old), fun ne => (ne same).elim⟩
  refine ⟨⟨?_, fun a ha b hb => Prefix.partial_injection dt a b (pass a ha) (pass b hb)⟩, ?_⟩
  · intro r hr
    refine ⟨(demand r hr).1, fun ne => ?_⟩
    have mem := (demand r hr).2 ne
    obtain ⟨hs, ht⟩ := coverage ok
    let whole : Piece := ⟨_, _, _, ok⟩
    exact ⟨whole.defines_nonempty (map_subset _ (subset_append_right ..)
        (hs.mem_iff.mp (mem_map_of_mem mem))),
      whole.exports_nonempty (map_subset _ (subset_append_right ..)
        (ht.mem_iff.mp (mem_map_of_mem mem)))⟩
  · intro r hr
    obtain ⟨pending, changed⟩ := mem_required.mp hr
    exact (demand r pending).2 changed

/-- Every successful completion must supply each changed pair. -/
theorem forced (h : summarize p = some s)
    (ok : audit (p.src ++ src) (p.tgt ++ tgt) (p.ren ++ ren) = true) :
    required s ⊆ ren :=
  (restrictions h ok).2

theorem necessary (h : summarize p = some s)
    (ok : audit (p.src ++ src) (p.tgt ++ tgt) (p.ren ++ ren) = true) :
    feasible s :=
  (restrictions h ok).1

/-! ## Constructing a least completion -/

private theorem names_providers (m : List Rename) (key : Rename → String) :
    names (providers m key) = m.map key := by
  simp [names, providers, Function.comp_def]

private theorem provider_audit {m : List Rename} (ne : m ≠ [])
    (ds : (m.map Rename.source).Nodup) (dt : (m.map Rename.target).Nodup)
    (valid : ∀ r ∈ m, r.source ≠ "" ∧ r.target ≠ "") :
    audit (providers m Rename.source) (providers m Rename.target) m = true := by
  have formed (key : Rename → String) (nd : (m.map key).Nodup)
      (namesOk : ∀ r ∈ m, key r ≠ "") : wellFormed (providers m key) = true := by
    rw [wellFormed, names_providers]
    simpa [providers, nd, ne] using namesOk
  have fs := formed _ ds (fun r hr => (valid r hr).1)
  have ft := formed _ dt (fun r hr => (valid r hr).2)
  simp only [audit, fs, ft, ds, dt, decide_true, Bool.true_and, Bool.and_true, Bool.and_eq_true,
    beq_iff_eq, names_providers, all_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    String.isEmpty_eq_false_iff, bodiesCorrespond]
  refine ⟨⟨⟨by simp [providers], by simp [providers]⟩, ?_⟩, ?_⟩
  · intro r hr
    exact ⟨⟨valid r hr, mem_map_of_mem hr⟩, mem_map_of_mem hr⟩
  · intro d hd
    obtain ⟨r, hr, rfl⟩ := mem_map.mp hd
    have nd : (names (providers m Rename.target)).Nodup := by rwa [names_providers]
    have found : find (providers m Rename.target) r.target = some ⟨r.target, [.value ""]⟩ :=
      find_of_mem nd (mem_map_of_mem hr)
    simp [lookup_of_mem ds hr, found, corresponds]

private theorem provider_link (p : Block) {m : List Rename}
    (ds : (m.map Rename.source).Nodup) (dt : (m.map Rename.target).Nodup)
    (valid : ∀ r ∈ m, r.source ≠ "" ∧ r.target ≠ "") :
    close (link (summarize p) (some ⟨m, []⟩)) =
      audit (p.src ++ providers m Rename.source) (p.tgt ++ providers m Rename.target)
        (p.ren ++ m) := by
  by_cases empty : m = []
  · subst m
    simp [link_empty, close_summarize, providers]
  let q : Block := {
    src := providers m Rename.source
    tgt := providers m Rename.target
    ren := m
    nonempty := by simp [providers, empty]
    sources := by rw [names_providers]
    targets := by rw [names_providers] }
  have ok : close (summarize q) = true :=
    (close_summarize q).trans (provider_audit empty ds dt valid)
  have prep : summarize q = some ⟨m, []⟩ := by
    cases k : summarize q with
    | none => simp [k, close] at ok
    | some t =>
      obtain ⟨eq, spec⟩ := summary_spec k
      have noPending : t.pending = [] := by
        apply eq_nil_iff_forall_not_mem.mpr
        intro r hr
        obtain ⟨_, d, hd, c, _, pair⟩ := (spec r).mp hr
        obtain ⟨e, _, rfl⟩ := mem_map.mp hd
        have impossible := (of_mem_zip pair).1
        simp at impossible
      change some t = some ⟨q.ren, []⟩
      rw [← eq, ← noPending]
  rw [← prep, summarize_append, close_summarize]
  rfl

/-- A fresh endpoint uniquely determines its pair among the demands. Adding
the required declarations keeps each such endpoint unique and leaves the
identities free. Apply this separately to source and target. -/
private theorem endpoints (key : Rename → String) (nd : (s.ren.map key).Nodup)
    (out : ∀ a ∈ s.pending, key a ∉ s.ren.map key)
    (inj : ∀ a ∈ s.pending, ∀ b ∈ s.pending, key a = key b → a = b) :
    ((s.ren ++ required s).map key).Nodup ∧
      ∀ a ∈ s.pending, a.source = a.target → key a ∉ (s.ren ++ required s).map key := by
  rw [map_append, nodup_append]
  refine ⟨⟨nd, ?_, ?_⟩, ?_⟩
  · exact pairwise_map.mpr (Pairwise.imp_of_mem (fun ha hb ne same =>
      ne (inj _ (mem_required.mp ha).1 _ (mem_required.mp hb).1 same)) (required_nodup s))
  · intro a ha b hb same
    obtain ⟨r, hr, rfl⟩ := mem_map.mp hb
    exact out r (mem_required.mp hr).1 (same ▸ ha)
  · intro a ha eq
    rw [mem_append, not_or]
    refine ⟨out a ha, fun mem => ?_⟩
    obtain ⟨b, hb, same⟩ := mem_map.mp mem
    obtain ⟨seen, changed⟩ := mem_required.mp hb
    exact changed (inj b seen a ha same ▸ eq)

/-- Supply just the changed pairs. No dependency ordering is needed. -/
theorem witness (h : summarize p = some s) (f : feasible s) :
    audit (p.src ++ providers (required s) Rename.source)
      (p.tgt ++ providers (required s) Rename.target) (p.ren ++ required s) = true := by
  obtain ⟨ds, dt⟩ := summary_nodup h
  obtain ⟨ns, freeS⟩ := endpoints _ ds (fun _ hr => fresh h hr)
    (fun a ha b hb same => eq_of_fields same ((f.2 a ha b hb).mp same))
  obtain ⟨nt, freeT⟩ := endpoints _ dt (fun r hr => (f.1 r hr).1)
    (fun a ha b hb same => eq_of_fields ((f.2 a ha b hb).mpr same) same)
  have closed : close (link (some s) (some ⟨required s, []⟩)) = true := by
    rw [close_link_iff]
    refine ⟨ns, nt, ?_⟩
    change ∀ r ∈ s.pending ++ [], Prefix.accepts (s.ren ++ required s) r = true
    rw [append_nil]
    intro r hr
    rw [accepts_iff ns]
    by_cases same : r.source = r.target
    · exact .inr ⟨same, freeS r hr same, freeT r hr same⟩
    · exact .inl (mem_append_right _ (mem_required.mpr ⟨hr, same⟩))
  rw [map_append, nodup_append] at ns nt
  have valid (r : Rename) (hr : r ∈ required s) : r.source ≠ "" ∧ r.target ≠ "" := by
    obtain ⟨pending, changed⟩ := mem_required.mp hr
    exact (f.1 r pending).2 changed
  rw [← provider_link p ns.2.1 nt.2.1 valid, h]
  exact closed

/-- A summary can be completed by arbitrary suffix lists exactly when its
own pending pairs meet the local conditions. -/
theorem completion_iff (h : summarize p = some s) :
    (∃ (src tgt : Artifact) (ren : List Rename),
      audit (p.src ++ src) (p.tgt ++ tgt) (p.ren ++ ren) = true) ↔ feasible s :=
  ⟨fun ⟨_, _, _, ok⟩ => necessary h ok, fun f => ⟨_, _, _, witness h f⟩⟩

namespace Examples

private def client (rs : List Rename) : Block :=
  ⟨[⟨"client", rs.map fun r => .reference r.source⟩],
    [⟨"public", rs.map fun r => .reference r.target⟩],
    [⟨"client", "public"⟩], by simp, .refl _, .refl _⟩

private def requests (rs : List Rename) : Summary := ⟨[⟨"client", "public"⟩], rs⟩

private def succeeds (rs m : List Rename) : Prop :=
  let p := client rs
  summarize p = some (requests rs) ∧ required (requests rs) = m ∧
    audit (p.src ++ providers m Rename.source) (p.tgt ++ providers m Rename.target)
      (p.ren ++ m) = true

/-- Repetition requires no extra declaration. The two providers may swap names. -/
theorem duplicate_cycle :
    succeeds [⟨"a", "b"⟩, ⟨"b", "a"⟩, ⟨"a", "b"⟩] [⟨"a", "b"⟩, ⟨"b", "a"⟩] := by
  unfold succeeds
  decide

/-- Even the empty spelling can remain an unchanged external reference. -/
theorem empty_suffix : succeeds [⟨"", ""⟩, ⟨"x", "x"⟩] [] := by
  unfold succeeds
  decide

private def impossible (rs : List Rename) : Prop :=
  let p := client rs
  summarize p = some (requests rs) ∧
    ∀ (src tgt : Artifact) (ren : List Rename),
      audit (p.src ++ src) (p.tgt ++ tgt) (p.ren ++ ren) = false

private theorem refuses {rs : List Rename} (prep : summarize (client rs) = some (requests rs))
    (bad : ¬ feasible (requests rs)) : impossible rs := by
  refine ⟨prep, fun _ _ _ => ?_⟩
  rw [← Bool.not_eq_true]
  exact fun ok => bad (necessary prep ok)

/-- Two different images or two different preimages prevent completion. -/
theorem conflicting_changes :
    impossible [⟨"a", "b"⟩, ⟨"a", "c"⟩] ∧ impossible [⟨"a", "c"⟩, ⟨"b", "c"⟩] := by
  constructor <;> apply refuses <;> decide

/-- A fixed reference can conflict at either end of a changed pair. -/
theorem unchanged_conflicts :
    impossible [⟨"a", "a"⟩, ⟨"a", "b"⟩] ∧ impossible [⟨"a", "b"⟩, ⟨"b", "b"⟩] := by
  constructor <;> apply refuses <;> decide

/-- An occupied local target precludes both capture and a new provider. -/
theorem occupied :
    impossible [⟨"public", "public"⟩] ∧ impossible [⟨"a", "public"⟩] := by
  constructor <;> apply refuses <;> decide

theorem empty_endpoints : impossible [⟨"", "b"⟩] ∧ impossible [⟨"a", ""⟩] := by
  constructor <;> apply refuses <;> decide

end Examples

end Merci.Correspondence.Completion

#print axioms Merci.Correspondence.Completion.mem_required
#print axioms Merci.Correspondence.Completion.required_nodup
#print axioms Merci.Correspondence.Completion.coverage
#print axioms Merci.Correspondence.Completion.forced
#print axioms Merci.Correspondence.Completion.necessary
#print axioms Merci.Correspondence.Completion.witness
#print axioms Merci.Correspondence.Completion.completion_iff
#print axioms Merci.Correspondence.Completion.Examples.duplicate_cycle
#print axioms Merci.Correspondence.Completion.Examples.empty_suffix
#print axioms Merci.Correspondence.Completion.Examples.conflicting_changes
#print axioms Merci.Correspondence.Completion.Examples.unchanged_conflicts
#print axioms Merci.Correspondence.Completion.Examples.occupied
#print axioms Merci.Correspondence.Completion.Examples.empty_endpoints
