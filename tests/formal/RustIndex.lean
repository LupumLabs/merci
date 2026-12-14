import RustRecords
import RustFold
import Obligations

namespace Merci.Correspondence.RustIndex
open Aeneas Aeneas.Std Result
open RustText RustRecords RustFold Obligations
open MerciCapture.audit.correspondence (Destination)

abbrev Index := String → Option Nat

def empty : Index := fun _ => none

private def record (index : Index) (key : String) (position : Nat) : Index :=
  fun x => if x = key then some position else index x

/-- Insertion replaces the entry and reports whether the name was absent. -/
def insertFn : core.ops.function.FnMut Index (Str × Std.Usize × Std.Usize) Bool where
  FnOnceInst := ⟨fun index args => ok (index (text args.1)).isNone⟩
  call_mut index args :=
    let key := text args.1
    ok ((index key).isNone, record index key args.2.1.val)

structure Indexed (ds : List RustDecl) (index : Index) : Prop where
  get : ∀ x i, index x = some i → ∃ d, ds[i]? = some d ∧ text d.name = x
  covers : ∀ x, (index x).isSome = true ↔ x ∈ names (ds.map decl)

variable {ds : List RustDecl} {index : Index}

private theorem extend {d : RustDecl} {i n : Std.Usize} {next : Index}
    (h : Indexed ds index) (position : i.val = ds.length)
    (call : insertFn.call_mut index (d.name, i, n) = ok (true, next)) :
    Indexed (ds ++ [d]) next := by
  have written : next = record index (text d.name) i.val :=
    congrArg Prod.snd (Result.ok.inj call).symm
  rw [written, position]
  constructor
  · intro x j hit
    by_cases eq : x = text d.name
    · simp only [record, eq, ↓reduceIte, Option.some.injEq] at hit
      refine ⟨d, ?_, eq.symm⟩
      rw [← hit, List.getElem?_append_right le_rfl, Nat.sub_self]
      rfl
    · simp only [record, eq, ↓reduceIte] at hit
      obtain ⟨old, get, same⟩ := h.get x j hit
      obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp get
      exact ⟨old, (List.getElem?_append_left lt).trans get, same⟩
  · intro x
    by_cases eq : x = text d.name <;> simp [record, eq, h.covers, names, decl]

variable {step : Index → Std.Usize → RustDecl → Result (Checked Index)}

private theorem indexed_append
    (insert : ∀ {a i d b}, step a i d = ok (.Ok b) →
      ∃ n, insertFn.call_mut a (d.name, i, n) = ok (true, b))
    {before : List RustDecl} {start : Index} (h : Indexed before start)
    (run : Runs step before.length ds start index) : Indexed (before ++ ds) index := by
  induction ds generalizing before start with
  | nil =>
    change index = start at run
    simpa [run] using h
  | cons d ds ih =>
    obtain ⟨i, next, position, call, tail⟩ := run
    obtain ⟨n, write⟩ := insert call
    have added := extend h position write
    simpa only [List.append_assoc, List.singleton_append] using
      ih added (by simpa using tail)

/-- The successful declaration pass indexes exactly the names it visits. -/
theorem indexed
    (insert : ∀ {a i d b}, step a i d = ok (.Ok b) →
      ∃ n, insertFn.call_mut a (d.name, i, n) = ok (true, b))
    (run : Runs step 0 ds empty index) : Indexed ds index := by
  have init : Indexed [] empty := by constructor <;> simp [empty, names]
  exact indexed_append insert init run

def image (index : Index) (dst : List Destination) (x : Str) : Option Str :=
  (index (text x)).bind fun i => dst[i]?.map fun c => c.target.name

/-- A full destination array makes a missing image equivalent to a missing source. -/
theorem images {p : Block} {dst : List Destination}
    (src : ds.map decl = p.src) (h : Indexed ds index) (len : dst.length = ds.length)
    (x : Str) : image index dst x = none ↔ lookup p.ren (text x) = none := by
  have absent : lookup p.ren (text x) = none ↔ index (text x) = none := by
    rw [← Option.not_isSome_iff_eq_none (o := index _), h.covers, src, ← p.sources.mem_iff]
    simp [lookup, List.find?_eq_none]
  rw [absent, image]
  cases key : index (text x) with
  | none => simp
  | some i =>
    obtain ⟨d, get, _⟩ := h.get _ i key
    obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp get
    have bound : i < dst.length := by rwa [len]
    simp [List.getElem?_eq_getElem bound]

end Merci.Correspondence.RustIndex

#print axioms Merci.Correspondence.RustIndex.indexed
#print axioms Merci.Correspondence.RustIndex.images
