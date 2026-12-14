import Aeneas

namespace Merci.Correspondence.RustText
open Aeneas Aeneas.Std Result

/- Rust's length and equality operations inspect the raw byte slices. -/
def byteLen (r : Str) : Result Std.Usize := ok (Slice.len r)

def byteEmpty (r : Str) : Result Bool := ok r.val.isEmpty

def byteEq (r t : Str) : Result Bool := ok (r.val == t.val)

private def bytes (r : Str) : ByteArray :=
  ⟨(r.val.map fun b => UInt8.ofBitVec b.bv).toArray⟩

def Valid (r : Str) : Prop := (bytes r).IsValidUTF8

def text (r : Str) : String := (String.fromUTF8? (bytes r)).getD ""

private theorem text_bytes {r : Str} (hr : Valid r) : (text r).toByteArray = bytes r := by
  unfold Valid at hr
  unfold text String.fromUTF8?
  rw [dif_pos hr]
  rfl

theorem len_spec {r : Str} (hr : Valid r) :
    ∃ n, byteLen r = ok n ∧ n.val = (text r).utf8ByteSize := by
  refine ⟨Slice.len r, rfl, ?_⟩
  rw [Slice.len_val, ← String.size_toByteArray, text_bytes hr]
  simp [bytes, ByteArray.size]

theorem eq_spec {r t : Str} (hr : Valid r) (ht : Valid t) :
    byteEq r t = ok (text r == text t) := by
  apply congrArg ok
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, beq_iff_eq, ← String.toByteArray_inj, text_bytes hr, text_bytes ht]
  simp only [bytes, ByteArray.mk.injEq, Array.mk.injEq]
  exact (List.map_inj_right fun x y h => U8.bv_eq_imp_eq x y (congrArg UInt8.toBitVec h)).symm

end Merci.Correspondence.RustText

#print axioms Merci.Correspondence.RustText.len_spec
#print axioms Merci.Correspondence.RustText.eq_spec
