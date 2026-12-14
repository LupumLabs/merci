import Obligations

/-!
# Deferred references in source order

A destination occupies the slot of its source declaration. The target
artifact and the proposed map can each have a different order.
-/
namespace Merci.Correspondence.Alignment
open Obligations List

def externalPair (image : String → Option String) : Atom × Atom → Option Rename
  | (.reference x, .reference y) => if (image x).isNone then some ⟨x, y⟩ else none
  | _ => none

def pending (image : String → Option String) (src dst : Artifact) : List Rename :=
  (src.zip dst).flatMap fun (d, c) => (d.atoms.zip c.atoms).filterMap (externalPair image)

variable {p : Block} {s : Summary} (prepared : summarize p = some s)
  {dst : Artifact} (aligned : Forall₂ (fun d c =>
    c ∈ p.tgt ∧ (⟨d.name, c.name⟩ : Rename) ∈ p.ren) p.src dst)
include prepared aligned

private theorem traversal :
    pending (lookup p.ren) p.src dst = s.pending ∧
    Forall₂ (fun d c => d.atoms.length = c.atoms.length) p.src dst := by
  have unique := summary_nodup prepared
  rw [(summary_spec prepared).1] at unique
  obtain ⟨lengths, occurrences⟩ := summary_rows prepared
  rw [occurrences, filter_flatMap]
  generalize p.src = src at aligned lengths ⊢
  induction aligned with
  | nil => exact ⟨rfl, .nil⟩
  | @cons d c ds cs head _ ih =>
    have image : lookup p.ren d.name = some c.name := lookup_of_mem unique.1 head.2
    have selected : (lookup p.ren d.name).bind (find p.tgt) = some c := by
      rw [image, Option.bind_some, find_of_mem (p.targets.nodup_iff.mp unique.2) head.1]
    obtain ⟨arity, tail⟩ := forall_mem_cons.mp lengths
    obtain ⟨order, arities⟩ := ih tail
    refine ⟨?_, .cons (arity c selected) arities⟩
    simp only [pending, zip_cons_cons, flatMap_cons, selected, Option.elim_some,
      filter_filterMap] at order ⊢
    rw [order]
    congr 2
    funext pair
    obtain ⟨a, b⟩ := pair
    cases a <;> cases b <;> rfl

/-- Every external occurrence is retained, including unchanged and repeated pairs. -/
theorem order : pending (lookup p.ren) p.src dst = s.pending :=
  (traversal prepared aligned).1

/-- Zipping the bodies of matched declarations drops no atoms. -/
theorem arities : Forall₂ (fun d c => d.atoms.length = c.atoms.length) p.src dst :=
  (traversal prepared aligned).2

end Merci.Correspondence.Alignment

#print axioms Merci.Correspondence.Alignment.order
#print axioms Merci.Correspondence.Alignment.arities
