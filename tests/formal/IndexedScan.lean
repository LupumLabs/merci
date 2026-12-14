import EarlyRefusal

/-!
# The indexed callback in `obligations`

An occurrence includes the pair and any diagnostic data. The input is
the ordered stream of external references from a successful comparison.
The two mutable indexes are modeled by their lookup functions.
-/
namespace Merci.Correspondence.IndexedScan
open List Prefix

variable {α : Type} (pair : α → Rename)

inductive Action where
  | skip
  | block
  | keep

/-- The old image, if present, has already been compared to the target. -/
def afterInsert (same : Option Bool)
    (emptySource emptyTarget occupied used : Bool) : Action :=
  match same with
  | some true => .skip
  | some false => .block
  | none => if emptySource || emptyTarget || occupied || used then .block else .keep

structure State (α : Type) where
  images : String → Option String := fun _ => none
  targets : String → Bool := fun _ => false
  pending : List α := []
  blocked : Option α := none

def State.insertImage (s : State α) (r : Rename) : State α :=
  { s with images := fun x => if x = r.source then some r.target else s.images x }

def State.push (s : State α) (t : String) (o : α) : State α :=
  { s with targets := fun y => y == t || s.targets y, pending := s.pending ++ [o] }

def State.plan (s : State α) : EarlyRefusal.Plan α := ⟨s.pending, s.blocked⟩

/-- The image is overwritten even on a clash. Failed set insertion
leaves the target set unchanged. -/
def step (localTarget : String → Bool) (s : State α) (o : α) : State α :=
  let r := pair o
  if s.blocked.isSome || (r.source.isEmpty && r.target.isEmpty) then s
  else
    let same := (s.images r.source).map (· == r.target)
    let next := s.insertImage r
    match afterInsert same r.source.isEmpty r.target.isEmpty
        (localTarget r.target) (s.targets r.target) with
    | .skip => next
    | .block => { next with blocked := some o }
    | .keep => next.push r.target o

private def occupied (m : List Rename) (y : String) : Bool := decide (y ∈ m.map Rename.target)

def scanWith (m : List Rename) (rs : List α) : EarlyRefusal.Plan α :=
  (rs.foldl (step pair (occupied m)) {}).plan

theorem blocked_fold (localTarget : String → Bool) (s : State α) (rs : List α)
    (blocked : s.blocked.isSome) : rs.foldl (step pair localTarget) s = s := by
  induction rs with
  | nil => rfl
  | cons o os ih => simpa [step, blocked] using ih

/-- The empty identity is implicit in both indexes. Every indexed
target is free in the local map, so repeated pairs can skip that check. -/
private structure Represents (m seen : List Rename) (s : State α) : Prop where
  live : s.blocked = none
  free : ∀ r ∈ seen, r.target ∉ m.map Rename.target
  known : ∀ r, r ∈ seen ↔
    (r.source = "" ∧ r.target = "") ∨ s.images r.source = some r.target
  clash : ∀ r, conflict seen r = true ↔
    s.images r.source ≠ none ∨ r.source = "" ∨ r.target = "" ∨ s.targets r.target = true

private theorem initial (m : List Rename) (nonempty : "" ∉ m.map Rename.target) :
    Represents m [⟨"", ""⟩] ({} : State α) := by
  constructor
  · rfl
  · simpa [-mem_map]
  · rintro ⟨_, _⟩
    simp
  · intro r
    simp [conflict]

variable {m seen : List Rename} {s : State α}

private theorem Represents.push (h : Represents m seen s) (r : Rename) (o : α)
    (free : r.target ∉ m.map Rename.target) (fresh : ¬conflict seen r = true) :
    Represents m (r :: seen) ((s.insertImage r).push r.target o) := by
  rw [h.clash] at fresh
  constructor
  · exact h.live
  · exact forall_mem_cons.mpr ⟨free, h.free⟩
  · intro a
    rw [mem_cons, h.known]
    simp only [State.insertImage, State.push]
    cases a
    cases r
    grind
  · intro a
    simp only [conflict, any_cons, Bool.or_eq_true, beq_iff_eq, State.push, State.insertImage]
    have old := h.clash a
    unfold conflict at old
    grind

private theorem insert_same (r : Rename) (same : s.images r.source = some r.target) :
    s.insertImage r = s := by
  unfold State.insertImage
  congr
  funext x
  split <;> grind

private theorem step_eq (h : Represents m seen s) (o : α) :
    step pair (occupied m) s o =
      let r := pair o
      let next := s.insertImage r
      let blocked := { next with blocked := some o }
      if r.target ∈ m.map Rename.target then blocked
      else if r ∈ seen then s
      else if conflict seen r then blocked
      else next.push r.target o := by
  by_cases old : pair o ∈ seen
  · simp only [step, h.live, Option.isSome_none, Bool.false_or, Bool.and_eq_true,
      String.isEmpty_iff, h.free _ old, old, ↓reduceIte]
    split
    · rfl
    · rename_i notEmpty
      have same := ((h.known _).mp old).resolve_left notEmpty
      simp [same, afterInsert, insert_same _ same]
  · have fresh := mt (h.known _).mpr old
    simp only [not_or] at fresh
    simp only [step, h.live, Option.isSome_none, Bool.false_or, Bool.and_eq_true,
      String.isEmpty_iff, fresh.1, old, ↓reduceIte, h.clash]
    cases prev : s.images (pair o).source with
    | none =>
      simp only [Option.map_none, afterInsert, Bool.or_eq_true, String.isEmpty_iff,
        occupied, decide_eq_true_eq]
      grind
    | some t =>
      have ne : (t == (pair o).target) = false := by grind
      simp [ne, afterInsert]

private theorem fold_eq (rs : List α) (h : Represents m seen s) :
    (rs.foldl (step pair (occupied m)) s).plan =
      let rest := EarlyRefusal.scanAux pair m seen rs
      ⟨s.pending ++ rest.kept, rest.stop⟩ := by
  induction rs generalizing s seen with
  | nil => simp [State.plan, EarlyRefusal.scanAux, h.live]
  | cons o os ih =>
    rw [foldl_cons, step_eq pair h, EarlyRefusal.scanAux]
    dsimp only
    split
    · rw [blocked_fold _ _ _ _ (by rfl)]
      simp [State.plan, State.insertImage]
    · rename_i free
      split
      · exact ih h
      · split
        · rw [blocked_fold _ _ _ _ (by rfl)]
          simp [State.plan, State.insertImage]
        · rename_i fresh
          rw [ih (h.push _ _ free fresh)]
          simp [State.push, State.insertImage]

/-- The indexed scan keeps the same occurrences in order and saves
the same first impossible occurrence, including any attached site. -/
theorem scanWith_eq (m : List Rename) (rs : List α) (nonempty : "" ∉ m.map Rename.target) :
    scanWith pair m rs = EarlyRefusal.scan pair m rs := by
  simpa [scanWith, EarlyRefusal.scan] using fold_eq pair rs (initial m nonempty)

open Obligations

private theorem nonempty_targets {p : Block} {s : Summary} (h : summarize p = some s) :
    "" ∉ s.ren.map Rename.target := by
  rw [(summary_spec h).1, p.targets.mem_iff]
  by_cases wf : wellFormed p.tgt
  · intro empty
    obtain ⟨c, hc, eq⟩ := mem_map.mp empty
    simp only [wellFormed, Bool.and_eq_true, all_eq_true, Bool.not_eq_true'] at wf
    have := (wf.1.2 c hc).1
    simp [eq] at this
  · change (if (_ : Bool) then _ else none) = some s at h
    simp [wf] at h

/-- The target index can be built from the candidate declarations
in their own order. -/
theorem fold_targets {p : Block} {s : Summary} (h : summarize p = some s)
    (localTarget : String → Bool) (covers : ∀ y, localTarget y = true ↔ y ∈ names p.tgt)
    (rs : List α) :
    (rs.foldl (step pair localTarget) {}).plan = EarlyRefusal.scan pair s.ren rs := by
  have eq : localTarget = occupied s.ren := by
    funext y
    rw [Bool.eq_iff_iff, covers, occupied, decide_eq_true_eq, (summary_spec h).1, p.targets.mem_iff]
  rw [eq]
  exact scanWith_eq pair _ _ (nonempty_targets h)

private theorem project_aux (m seen : List Rename) (xs : List α) :
    let plan := EarlyRefusal.scanAux pair m seen xs
    let pairs := EarlyRefusal.scanAux id m seen (xs.map pair)
    plan.kept.Sublist xs ∧ plan.kept.map pair = pairs.kept ∧ plan.stop.map pair = pairs.stop := by
  induction xs generalizing seen with
  | nil => simp [EarlyRefusal.scanAux]
  | cons x xs ih =>
    simp only [EarlyRefusal.scanAux, map_cons, id_eq]
    split
    · simp
    · split
      · obtain ⟨kept, rest⟩ := ih seen
        exact ⟨kept.cons x, rest⟩
      · split
        · simp
        · obtain ⟨kept, eq, stop⟩ := ih (pair x :: seen)
          exact ⟨kept.cons_cons x, by rw [map_cons, eq], stop⟩

/-- Projecting away coordinates commutes with the indexed scan. Every
retained occurrence comes from the input, in the original order. -/
theorem project {p : Block} {s : Summary} (h : summarize p = some s)
    (localTarget : String → Bool) (covers : ∀ y, localTarget y = true ↔ y ∈ names p.tgt)
    (xs : List α) (order : xs.map pair = s.pending) :
    let plan := (xs.foldl (step pair localTarget) {}).plan
    let pairs := EarlyRefusal.scan id s.ren s.pending
    plan.kept.Sublist xs ∧ plan.kept.map pair = pairs.kept ∧ plan.stop.map pair = pairs.stop := by
  rw [fold_targets pair h localTarget covers, ← order]
  exact project_aux pair _ _ xs

end Merci.Correspondence.IndexedScan

#print axioms Merci.Correspondence.IndexedScan.blocked_fold
#print axioms Merci.Correspondence.IndexedScan.scanWith_eq
#print axioms Merci.Correspondence.IndexedScan.fold_targets
#print axioms Merci.Correspondence.IndexedScan.project
