import RawReadback
namespace RustTypedReadback

theorem from_utf8_roundtrip (s : String) : String.fromUTF8? s.toUTF8=some s := by
  unfold String.fromUTF8?
  have h : s.toUTF8.IsValidUTF8 := by exact s.isValidUTF8
  rw [dif_pos h]
  apply congrArg some
  apply String.toByteArray_inj.mp
  rfl

theorem decode_part_of_string (pre : Lean.Name) (bs : List Nat) (s : String)
    (bytes : (⟨(bs.map UInt8.ofNat).toArray⟩:ByteArray)=s.toUTF8)
    (roundtrip : s.toUTF8.toList.map UInt8.toNat=bs) :
    decodePart pre (.str bs)=some (Lean.Name.str pre s) := by
  change ((String.fromUTF8? ⟨(bs.map UInt8.ofNat).toArray⟩).bind fun x=>
    if x.toUTF8.toList.map UInt8.toNat=bs then some (Lean.Name.str pre x) else none)=some (Lean.Name.str pre s)
  rw [bytes,from_utf8_roundtrip]
  change (if s.toUTF8.toList.map UInt8.toNat=bs then some (Lean.Name.str pre s) else none)=some (Lean.Name.str pre s)
  rw [if_pos roundtrip]

theorem chain_parent_part (pre : Lean.Name) :
    decodePart pre (.str [84,105,110,121,67,104,97,105,110])=some (.str pre "TinyChain") :=
  by
    have hb : (⟨([84,105,110,121,67,104,97,105,110].map UInt8.ofNat).toArray⟩:ByteArray)="TinyChain".toUTF8 := rfl
    apply decode_part_of_string pre _ "TinyChain" hb
    rw [←hb]
    cbv

theorem chain_first_part (pre : Lean.Name) :
    decodePart pre (.str [102,105,114,115,116])=some (.str pre "first") :=
  by
    have hb : (⟨([102,105,114,115,116].map UInt8.ofNat).toArray⟩:ByteArray)="first".toUTF8 := rfl
    apply decode_part_of_string pre _ "first" hb
    rw [←hb]
    cbv

theorem chain_second_part (pre : Lean.Name) :
    decodePart pre (.str [115,101,99,111,110,100])=some (.str pre "second") :=
  by
    have hb : (⟨([115,101,99,111,110,100].map UInt8.ofNat).toArray⟩:ByteArray)="second".toUTF8 := rfl
    apply decode_part_of_string pre _ "second" hb
    rw [←hb]
    cbv

#print axioms from_utf8_roundtrip
#print axioms decode_part_of_string
#print axioms chain_parent_part
#print axioms chain_first_part
#print axioms chain_second_part
end RustTypedReadback
