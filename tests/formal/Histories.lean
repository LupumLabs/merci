import Provenance

/-!
# Which correlations must an evidence reader preserve?

Each feasible history lists the facts established at the selected revision.
The caller supplies all feasible alternatives. In particular this model
does not infer a publication history from a directory of records.

A positive policy can ignore any history containing another feasible history.
We compute the remaining antichain and characterize exactly which histories
two snapshots must share to agree on every positive policy.
-/
namespace Merci.Provenance.Histories
open List

variable {E : Type}

/-- An inconsistent observation with no feasible history establishes nothing.
A feasible history with no facts is a different input. -/
def supports (xs : List (List E)) (policy : Policy E) : Prop :=
  xs ≠ [] ∧ ∀ x ∈ xs, policy (fun e => e ∈ x)

def Agree (xs ys : List (List E)) : Prop :=
  ∀ policy, Positive policy → (supports xs policy ↔ supports ys policy)

/-- Every history in ys has a witness in xs establishing at most as much. -/
def Covers (xs ys : List (List E)) : Prop :=
  ∀ y ∈ ys, ∃ x ∈ xs, x ⊆ y

variable {xs ys zs : List (List E)}

private theorem Covers.trans (xy : Covers xs ys) (yz : Covers ys zs) : Covers xs zs := by
  intro z hz
  obtain ⟨y, hy, sub⟩ := yz _ hz
  obtain ⟨x, hx, le⟩ := xy _ hy
  exact ⟨x, hx, le.trans sub⟩

private theorem transfer (xy : Covers xs ys) (yz : Covers ys xs)
    {p : Policy E} (hp : Positive p) (h : supports xs p) : supports ys p := by
  constructor
  · obtain ⟨x, hx⟩ := exists_mem_of_ne_nil _ h.1
    obtain ⟨y, hy, _⟩ := yz _ hx
    exact ne_nil_of_mem hy
  · intro y hy
    obtain ⟨x, hx, sub⟩ := xy _ hy
    exact hp _ _ (fun _ h => sub h) (h.2 _ hx)

/-- A separating policy asks whether at least one complete alternative
from the first observation was established. -/
private theorem necessary (same : Agree xs ys) : Covers xs ys := by
  intro y hy
  have nonempty : xs ≠ [] := ((same (fun _ => True) (fun _ _ _ _ => trivial)).mpr
    ⟨ne_nil_of_mem hy, fun _ _ => trivial⟩).1
  let p : Policy E := fun facts => ∃ x ∈ xs, ∀ e ∈ x, facts e
  have pos : Positive p := by
    rintro a b more ⟨x, hx, sub⟩
    exact ⟨x, hx, fun e he => more e (sub e he)⟩
  have h : supports xs p := ⟨nonempty, fun x hx => ⟨x, hx, fun _ he => he⟩⟩
  obtain ⟨x, hx, sub⟩ := ((same p pos).mp h).2 _ hy
  exact ⟨x, hx, fun {_} he => sub _ he⟩

theorem agree_iff : Agree xs ys ↔ Covers xs ys ∧ Covers ys xs := by
  constructor
  · intro h
    exact ⟨necessary h, necessary (fun p hp => (h p hp).symm)⟩
  · rintro ⟨xy, yx⟩ _ hp
    exact ⟨transfer xy yx hp, transfer yx xy hp⟩

def Antichain (xs : List (List E)) :=
  xs.Pairwise (fun x y => ¬ x ⊆ y ∧ ¬ y ⊆ x)

private def insertMinimal [DecidableEq E] (x : List E) (xs : List (List E)) :=
  if ∃ y ∈ xs, y ⊆ x then xs else x :: xs.filter (fun y => decide (¬ x ⊆ y))

def minima [DecidableEq E] (xs : List (List E)) := xs.foldr insertMinimal []

/-- Every retained history is feasible. Every feasible history contains a
retained history. Equal sets in different orders need only one representative. -/
theorem minima_spec [DecidableEq E] (xs : List (List E)) :
    minima xs ⊆ xs ∧ Covers (minima xs) xs ∧ Antichain (minima xs) := by
  induction xs with
  | nil => simp [minima, Covers, Antichain]
  | cons x xs ih =>
    obtain ⟨sub, covers, anti⟩ := ih
    change insertMinimal x (minima xs) ⊆ _ ∧ Covers (insertMinimal x (minima xs)) _ ∧
      Antichain (insertMinimal x (minima xs))
    unfold insertMinimal
    split
    · rename_i old
      refine ⟨fun {_} h => mem_cons_of_mem _ (sub h), ?_, anti⟩
      intro y hy
      rcases mem_cons.mp hy with rfl | h
      · exact old
      · exact covers _ h
    · rename_i fresh
      refine ⟨?_, ?_, ?_⟩
      · intro y hy
        rcases mem_cons.mp hy with rfl | h
        · exact mem_cons_self
        · exact mem_cons_of_mem _ (sub (mem_filter.mp h).1)
      · intro y hy
        rcases mem_cons.mp hy with rfl | h
        · exact ⟨_, mem_cons_self, Subset.refl _⟩
        obtain ⟨z, hz, le⟩ := covers _ h
        by_cases smaller : x ⊆ z
        · exact ⟨x, mem_cons_self, smaller.trans le⟩
        · exact ⟨z, mem_cons_of_mem _ (mem_filter.mpr ⟨hz, decide_eq_true smaller⟩), le⟩
      · refine pairwise_cons.mpr ⟨?_, Pairwise.filter _ anti⟩
        intro y hy
        obtain ⟨mem, no⟩ := mem_filter.mp hy
        exact ⟨of_decide_eq_true no, fun le => fresh ⟨y, mem, le⟩⟩

theorem minima_agree [DecidableEq E] (xs : List (List E)) : Agree (minima xs) xs := by
  obtain ⟨sub, covers, _⟩ := minima_spec xs
  exact agree_iff.mpr ⟨covers, fun y hy => ⟨y, sub hy, Subset.refl _⟩⟩

private theorem incomparable {x y : List E} (anti : Antichain xs)
    (hx : x ∈ xs) (hy : y ∈ xs) (sub : x ⊆ y) : x = y := by
  induction xs with
  | nil => contradiction
  | cons z zs ih =>
    obtain ⟨head, tail⟩ := pairwise_cons.mp anti
    rcases mem_cons.mp hx with rfl | inX <;> rcases mem_cons.mp hy with rfl | inY
    · rfl
    · exact False.elim ((head _ inY).1 sub)
    · exact False.elim ((head _ inX).2 sub)
    · exact ih tail inX inY

/-- Inclusion of families, up to the set of facts in each history. -/
def Represented (xs ys : List (List E)) :=
  ∀ x ∈ xs, ∃ y ∈ ys, x ⊆ y ∧ y ⊆ x

private theorem represented (anti : Antichain xs) (xy : Covers xs ys)
    (yx : Covers ys xs) : Represented xs ys := by
  intro x hx
  obtain ⟨y, hy, le⟩ := yx x hx
  obtain ⟨z, hz, sub⟩ := xy y hy
  have eq := incomparable anti hz hx (sub.trans le)
  exact ⟨y, hy, eq ▸ sub, le⟩

private theorem back (rep : Represented xs ys) : Covers ys xs := by
  intro x hx
  obtain ⟨y, hy, _, le⟩ := rep x hx
  exact ⟨y, hy, le⟩

/-- The antichain is unique up to order and repeated facts. -/
theorem full_abstraction [DecidableEq E] (xs ys : List (List E)) :
    Agree xs ys ↔ Represented (minima xs) (minima ys) ∧ Represented (minima ys) (minima xs) := by
  obtain ⟨x, x'⟩ := agree_iff.mp (minima_agree xs)
  obtain ⟨y, y'⟩ := agree_iff.mp (minima_agree ys)
  rw [agree_iff]
  constructor
  · rintro ⟨xy, yx⟩
    have f := (x.trans xy).trans y'
    have g := (y.trans yx).trans x'
    exact ⟨represented (minima_spec xs).2.2 f g, represented (minima_spec ys).2.2 g f⟩
  · rintro ⟨a, b⟩
    exact ⟨(x'.trans (back b)).trans y, (y'.trans (back a)).trans x⟩

/-- Combining independent observations permits every pair of histories. -/
def together (xs ys : List (List E)) : List (List E) :=
  xs.flatMap fun x => ys.map (x ++ ·)

private theorem combine {us vs : List (List E)} (xu : Covers xs us) (yv : Covers ys vs) :
    Covers (together xs ys) (together us vs) := by
  intro w hw
  obtain ⟨u, hu, rest⟩ := mem_flatMap.mp hw
  obtain ⟨v, hv, rfl⟩ := mem_map.mp rest
  obtain ⟨x, hx, le⟩ := xu u hu
  obtain ⟨y, hy, sub⟩ := yv v hv
  refine ⟨x ++ y, mem_flatMap.mpr ⟨x, hx, mem_map.mpr ⟨y, hy, rfl⟩⟩, ?_⟩
  intro e he
  exact mem_append.mpr (Or.imp (fun h => le h) (fun h => sub h) (mem_append.mp he))

theorem prune_before_product [DecidableEq E] (xs ys : List (List E)) :
    Agree (together (minima xs) (minima ys)) (together xs ys) := by
  obtain ⟨x, x'⟩ := agree_iff.mp (minima_agree xs)
  obtain ⟨y, y'⟩ := agree_iff.mp (minima_agree ys)
  exact agree_iff.mpr ⟨combine x y, combine x' y'⟩

/-- Applying a later observation to the minima alone is correct on every
input precisely when it retains all subsets of each retained history. -/
theorem filter_iff [DecidableEq E] (keep : List E → Bool) :
    (∀ xs, Agree ((minima xs).filter keep) (xs.filter keep)) ↔
    (∀ x y, x ⊆ y → keep y → keep x) := by
  constructor
  · intro all x y le ok
    have one : minima [y, x] = [x] := by
      simp [minima, insertMinimal, le]
    have cov := (agree_iff.mp (all [y, x])).1
    rw [one] at cov
    obtain ⟨z, hz, _⟩ := cov y (mem_filter.mpr ⟨mem_cons_self, ok⟩)
    obtain ⟨hz, yes⟩ := mem_filter.mp hz
    exact mem_singleton.mp hz ▸ yes
  · intro down xs
    obtain ⟨sub, covers, _⟩ := minima_spec xs
    refine agree_iff.mpr ⟨?_, fun x hx => ⟨x, filter_subset keep sub hx, Subset.refl _⟩⟩
    intro y hy
    obtain ⟨mem, yes⟩ := mem_filter.mp hy
    obtain ⟨x, hx, le⟩ := covers _ mem
    exact ⟨x, mem_filter.mpr ⟨hx, down x y le yes⟩, le⟩

namespace Examples
open Step
deriving instance DecidableEq for Step

private def separate := [[direct], [Step.extract, prove]]
private def correlated := [[], [direct, Step.extract, prove]]

/-- Both observations leave every individual step uncertain. Only the
first guarantees that a complete route was taken. -/
theorem routes :
    (∀ e : Step, (∀ x ∈ separate, e ∈ x) ↔ (∀ x ∈ correlated, e ∈ x)) ∧
    supports separate eitherRoute ∧ ¬supports correlated eitherRoute := by
  constructor
  · intro e
    cases e <;> decide
  · simp [supports, separate, correlated, eitherRoute]

/-- A later receipt can select a history already discarded. Filter feasible
histories before pruning if more observations may arrive. -/
private def receipt (xs : List (List Step)) := xs.filter (fun x => decide (prove ∈ x))

theorem conditioning :
    let xs := [[Step.extract], [Step.extract, prove]]
    supports (receipt xs) eitherRoute ∧ ¬supports (receipt (minima xs)) eitherRoute := by
  have first : receipt [[Step.extract], [Step.extract, prove]] = [[Step.extract, prove]] := by decide
  have second : receipt (minima [[Step.extract], [Step.extract, prove]]) = [] := by decide
  simp [first, second, supports, eitherRoute]

example : ¬supports ([] : List (List Step)) (fun _ => True) ∧
    supports ([[]] : List (List Step)) (fun _ => True) := by simp [supports]

end Examples
end Merci.Provenance.Histories

#print axioms Merci.Provenance.Histories.agree_iff
#print axioms Merci.Provenance.Histories.minima_spec
#print axioms Merci.Provenance.Histories.minima_agree
#print axioms Merci.Provenance.Histories.full_abstraction
#print axioms Merci.Provenance.Histories.prune_before_product
#print axioms Merci.Provenance.Histories.filter_iff
#print axioms Merci.Provenance.Histories.Examples.routes
#print axioms Merci.Provenance.Histories.Examples.conditioning
