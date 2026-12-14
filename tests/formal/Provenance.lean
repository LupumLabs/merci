/-!
# What can a reader establish about a run?

Fix a visible snapshot, including the pin, policy, input bytes, tool identities,
outcomes and schema-1 records. Vary only the revision at which each record was
produced. The model assumes those variations can leave the snapshot unchanged.
It applies to byte-identical reruns, not to arbitrary changes of source.

A trusted witness can additionally reveal the origin of some records.
-/

namespace Merci.Provenance

variable {Evidence Revision : Type}

abbrev History (Evidence Revision : Type) := Evidence → Revision
abbrev Policy (Evidence : Type) := (Evidence → Prop) → Prop

/-- A support may use alternatives and premises. More established origins cannot hurt it. -/
def Positive (policy : Policy Evidence) : Prop :=
  ∀ p q, (∀ e, p e → q e) → policy p → policy q

/-- The reader can rely on a fact only if all histories it cannot distinguish agree. -/
def Certain (visible : Evidence → Prop) (actual : History Evidence Revision)
    (fact : History Evidence Revision → Prop) : Prop :=
  ∀ other, (∀ e, visible e → other e = actual e) → fact other

/-- Given an indistinguishable older run, withholding every unwitnessed origin
    is both sound and maximally permissive for positive policies. -/
theorem certain_iff_witnessed {policy : Policy Evidence} (positive : Positive policy)
    {old pin : Revision} (different : old ≠ pin)
    (visible : Evidence → Prop) (actual : History Evidence Revision) :
    Certain visible actual (fun h => policy (fun e => h e = pin)) ↔
      policy (fun e => visible e ∧ actual e = pin) := by
  classical
  constructor
  · intro certain
    let other := fun e => if visible e then actual e else old
    have h := certain other (fun e seen => if_pos seen)
    refine positive _ _ ?_ h
    intro e atPin
    by_cases seen : visible e
    · exact ⟨seen, (if_pos seen : other e = actual e).symm.trans atPin⟩
    · exact False.elim (different ((if_neg seen : other e = old).symm.trans atPin))
  · intro holds other agree
    exact positive _ _ (fun e h => (agree e h.1).trans h.2) holds

/-- Even if all checks really ran at the pin, the snapshot alone cannot
    establish any policy requiring at least one such check. -/
theorem no_run_receipt {policy : Policy Evidence} (positive : Positive policy)
    (nonvacuous : ¬policy (fun _ => False)) {old pin : Revision} (different : old ≠ pin) :
    ¬Certain (fun _ => False) (fun _ : Evidence => pin) (fun h => policy (fun e => h e = pin)) := by
  rw [certain_iff_witnessed positive different]
  exact fun holds => nonvacuous (positive _ _ (fun _ h => h.1) holds)

inductive Step where
  | extract | prove | direct

/-- A direct check is an alternative to a generated correspondence plus a theorem. -/
def eitherRoute (established : Step → Prop) : Prop :=
  established .direct ∨ (established .extract ∧ established .prove)

theorem eitherRoute_positive : Positive eitherRoute := by
  intro _ _ more
  exact Or.imp (more .direct) (And.imp (more .extract) (more .prove))

/-- A theorem receipt alone cannot establish an implementation rerun. -/
example {old pin : Revision} (different : old ≠ pin) :
    ¬Certain (fun e => e = Step.prove) (fun _ => pin) (fun h => eitherRoute (fun e => h e = pin)) := by
  rw [certain_iff_witnessed eitherRoute_positive different]
  simp [eitherRoute]

/-- Facts about individual records shared by every feasible history. -/
def common (possible : (Evidence → Prop) → Prop) (e : Evidence) : Prop :=
  ∀ established, possible established → established e

/-- Reducing uncertainty to one bit per record answers *every* positive query
    exactly iff the intersection is itself a feasible set of established origins. -/
theorem exact_iff_feasible (possible : (Evidence → Prop) → Prop) :
    (∀ policy, Positive policy →
      ((∀ p, possible p → policy p) ↔ policy (common possible))) ↔
    possible (common possible) := by
  constructor
  · intro exact
    let extendsWitness := fun q : Evidence → Prop => ∃ p, possible p ∧ ∀ e, p e → q e
    have positive : Positive extendsWitness := by
      rintro p q more ⟨w, hw, below⟩
      exact ⟨w, hw, fun e h => more e (below e h)⟩
    obtain ⟨p, hp, below⟩ := (exact _ positive).mp (fun p hp => ⟨p, hp, fun _ h => h⟩)
    have eq : p = common possible := by
      funext e
      exact propext ⟨below e, fun h => h p hp⟩
    exact eq ▸ hp
  · intro feasible policy positive
    exact ⟨fun all => all _ feasible, fun h p hp => positive _ _ (fun _ fact => fact p hp) h⟩

/-- A batch receipt might establish that some complete route ran without
    revealing which. Conflating the two histories then loses a valid answer. -/
def alternatives (p : Step → Prop) : Prop :=
  p = (fun e => e = .direct) ∨ p = (fun e => e = .extract ∨ e = .prove)

example : (∀ p, alternatives p → eitherRoute p) ∧ ¬eitherRoute (common alternatives) := by
  constructor
  · rintro p (rfl | rfl) <;> simp [eitherRoute]
  · rintro (direct | ⟨extract, _⟩)
    · have h := direct _ (Or.inr rfl)
      simp at h
    · have h := extract _ (Or.inl rfl)
      simp at h

end Merci.Provenance

#print axioms Merci.Provenance.certain_iff_witnessed
#print axioms Merci.Provenance.no_run_receipt
#print axioms Merci.Provenance.exact_iff_feasible
