import Completion.Kernel
import Bounded

namespace Merci.Correspondence.RustRecords
open RustText
open MerciCapture.audit.correspondence (Reference)

abbrev RustAtom := MerciCapture.audit.correspondence.Atom
abbrev RustDecl := MerciCapture.audit.correspondence.Declaration

def atom : RustAtom → Atom
  | .Value x => .value (text x)
  | .Reference x => .reference (text x)

def ValidAtom : RustAtom → Prop
  | .Value x | .Reference x => Valid x

def decl (d : RustDecl) : Declaration := ⟨text d.name, d.atoms.val.map atom⟩

def ValidDecl (d : RustDecl) : Prop := Valid d.name ∧ ∀ a ∈ d.atoms.val, ValidAtom a

def pair (r : Reference) : Rename := ⟨text r.source, text r.target⟩

abbrev RustRename := MerciCapture.audit.correspondence.Rename

def rename (r : RustRename) : Rename := ⟨text r.source, text r.target⟩

def ValidRename (r : RustRename) : Prop := Valid r.source ∧ Valid r.target

end Merci.Correspondence.RustRecords
