import Bounded

/-!
# Why a coordinated edit needs more information

Two opposite cycles move exactly the same names. They agree on the outcome
of linking against every separately passing context. A client that updates
its reference in concert with one cycle distinguishes them.
-/
namespace Merci.Correspondence.OpenContext

private def triple : Artifact :=
  [⟨"a", [.value "v"]⟩, ⟨"b", [.value "v"]⟩, ⟨"c", [.value "v"]⟩]
private def first : Piece :=
  ⟨triple, triple, [⟨"a", "b"⟩, ⟨"b", "c"⟩, ⟨"c", "a"⟩], by decide⟩
private def second : Piece :=
  ⟨triple, triple, [⟨"a", "c"⟩, ⟨"b", "a"⟩, ⟨"c", "b"⟩], by decide⟩

private theorem same : first.Same second := by
  refine ⟨fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, ?_⟩
  intro r
  by_cases hr : r ∈ names triple
  · simp [names, triple] at hr
    rcases hr with rfl | rfl | rfl <;>
      unfold Piece.moved Piece.fixed Piece.defines Piece.exportsName <;> decide
  · simp [Piece.moved, Piece.defines, Piece.exportsName, first, second, hr]

/-- These cycles also have the same costs under every choice of limits. -/
theorem same_bounded (c : Piece) (l : Bounded.Limits) :
    Bounded.observe first c l = Bounded.observe second c l :=
  Bounded.sufficient ((Bounded.reduced_iff first second).mp ⟨same, rfl, rfl, rfl⟩) c l

private def readName (r : String) : Artifact := [⟨"client", [.reference r]⟩]
private def keepClient : List Rename := [⟨"client", "client"⟩]

/-- Agreement on all accepted contexts cannot justify reusing a summary
for contexts that need the provider's map to validate a coordinated edit. -/
theorem coordinated_separates :
    (∀ c : Piece, first.linked c = second.linked c) ∧
    audit (readName "a") (readName "b") keepClient = false ∧
    audit (first.src ++ readName "a") (first.tgt ++ readName "b")
      (first.ren ++ keepClient) = true ∧
    audit (second.src ++ readName "a") (second.tgt ++ readName "b")
      (second.ren ++ keepClient) = false := by
  exact ⟨(Piece.full_abstraction first second).mp same, by decide⟩
end Merci.Correspondence.OpenContext
#print axioms Merci.Correspondence.OpenContext.same_bounded
#print axioms Merci.Correspondence.OpenContext.coordinated_separates
