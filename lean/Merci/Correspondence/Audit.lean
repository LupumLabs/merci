import Batteries.Data.List.Perm

/-!
# Declaration correspondence

A renaming audit compares two artifacts, each a list of declarations whose
bodies are encoded as atoms, under a proposed map from source names to
target names. Values must agree exactly. A reference to a source declaration
must become a reference to its image. A reference to anything else must stay
as it is and must not name a target declaration, which would capture it.

`audit` is the acceptance condition of Marcellus's
`marcellus_audit::correspondence::audit` with every resource ceiling lifted:
ceilings only add refusals. It is written by hand, as the pinned translator
refuses the Rust function (returns inside nested loops), so it models the
algorithm and not, by any checked link, the code.
-/

namespace Merci.Correspondence

/-- One structural value or resolved reference. -/
inductive Atom where
  | value (text : String)
  | reference (name : String)
  deriving DecidableEq, Repr

/-- A declaration and its complete, ordered encoding. -/
structure Declaration where
  name : String
  atoms : List Atom
  deriving DecidableEq, Repr

/-- One proposed correspondence between declaration names. -/
structure Rename where
  source : String
  target : String
  deriving DecidableEq, Repr

/-- The names an artifact declares, in order. -/
def names (artifact : List Declaration) : List String :=
  artifact.map (·.name)

/-- The target the map gives `name`: the first entry whose source it is. -/
def lookup (map : List Rename) (name : String) : Option String :=
  (map.find? (·.source == name)).map (·.target)

/-- The declaration of `name` in an artifact. -/
def find (artifact : List Declaration) (name : String) : Option Declaration :=
  artifact.find? (·.name == name)

/-- Whether a candidate atom corresponds to a source atom. -/
def corresponds (source target : List String) (map : List Rename) : Atom → Atom → Bool
  | .value a, .value b => a == b
  | .reference a, .reference b =>
      if a ∈ source then lookup map a == some b else a == b && !decide (b ∈ target)
  | _, _ => false

/-- A non-empty artifact of distinct, non-empty names and non-empty encodings. -/
def wellFormed (artifact : List Declaration) : Bool :=
  !artifact.isEmpty &&
    artifact.all (fun d => !d.name.isEmpty && !d.atoms.isEmpty) &&
    decide (names artifact).Nodup

/-- Every source declaration's image has the same length and corresponding atoms. -/
def bodiesCorrespond (source target : List Declaration) (map : List Rename) : Bool :=
  source.all fun d =>
    match (lookup map d.name).bind (find target) with
    | some c =>
        d.atoms.length == c.atoms.length &&
          (d.atoms.zip c.atoms).all fun (a, b) => corresponds (names source) (names target) map a b
    | none => false

/-- The audit's acceptance condition, without resource ceilings. -/
def audit (source target : List Declaration) (map : List Rename) : Bool :=
  wellFormed source && wellFormed target &&
    source.length == target.length && source.length == map.length &&
    map.all (fun r =>
      !r.source.isEmpty && !r.target.isEmpty &&
        decide (r.source ∈ names source) && decide (r.target ∈ names target)) &&
    decide (map.map (·.source)).Nodup && decide (map.map (·.target)).Nodup &&
    bodiesCorrespond source target map

/-- The image of an atom under a renaming of the `inside` names. -/
def renameAtom (inside : List String) (σ : String → String) : Atom → Atom
  | .value text => .value text
  | .reference name => if name ∈ inside then .reference (σ name) else .reference name

/-- `target` is `source` with its declarations renamed by `σ`: a bijection of
names under which every body is renamed, and no external reference names a
target declaration. -/
structure Renaming (source target : List Declaration) (σ : String → String) : Prop where
  maps : ∀ n ∈ names source, σ n ∈ names target
  injective : ∀ a ∈ names source, ∀ b ∈ names source, σ a = σ b → a = b
  surjective : ∀ m ∈ names target, ∃ n ∈ names source, σ n = m
  renames : ∀ d ∈ source, ∃ c ∈ target,
    c.name = σ d.name ∧ c.atoms = d.atoms.map (renameAtom (names source) σ)
  uncaptured : ∀ d ∈ source, ∀ r, Atom.reference r ∈ d.atoms → r ∉ names source → r ∉ names target

/-- The function a map denotes, the identity off its sources. -/
def denote (map : List Rename) (name : String) : String :=
  (lookup map name).getD name

end Merci.Correspondence
