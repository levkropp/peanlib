import QuadNormAssociatedFormal
import NormUnitBridge
namespace Peanlib.QuadNormAssociatedRecovered
open Peanlib.Compare Peanlib.SignedEncoding Peanlib.ZsqrtdMulSupport Peanlib.QuadNormUnitRecovered Peanlib.QuadCleanRingRecovered
set_option maxHeartbeats 0
local instance eqvStable (a b:Code):Stable (Eqv a b) := by unfold Eqv;infer_instance
abbrev Formula := ∀ dp dn ap an bp bn cp cn ep en np nn ip iN jp jn:Nat,
 dp=0→Normal ⟨ap,an⟩→Normal ⟨bp,bn⟩→Normal ⟨dp,dn⟩→Normal ⟨cp,cn⟩→Normal ⟨ep,en⟩→
 Normal ⟨np,nn⟩→Eqv (qN ⟨dp,dn⟩ ⟨cp,cn⟩ ⟨ep,en⟩) ⟨np,nn⟩→Normal ⟨ip,iN⟩→Normal ⟨jp,jn⟩→
 Eqv (qReRaw ⟨dp,dn⟩ ⟨cp,cn⟩ ⟨ep,en⟩ ⟨ip,iN⟩ ⟨jp,jn⟩) (pc 1)→
 Eqv (qImRaw ⟨cp,cn⟩ ⟨ep,en⟩ ⟨ip,iN⟩ ⟨jp,jn⟩) (pc 0)→
 Eqv (qN ⟨dp,dn⟩ (qReRaw ⟨dp,dn⟩ ⟨ap,an⟩ ⟨bp,bn⟩ ⟨cp,cn⟩ ⟨ep,en⟩)
   (qImRaw ⟨ap,an⟩ ⟨bp,bn⟩ ⟨cp,cn⟩ ⟨ep,en⟩)) (qN ⟨dp,dn⟩ ⟨ap,an⟩ ⟨bp,bn⟩)
theorem checked : Formula := Peanlib.QuadNormAssociatedFormal.exportedNegative
abbrev qAssoc {d:Int}(x y:Zsqrtd d):Prop := @Associated (Zsqrtd d) (qMonoid d) x y
theorem exactAssociated {d:Int}(hd:Int.le d 0){x y:Zsqrtd d}(h:qAssoc x y):qNR x=qNR y := by
 obtain ⟨u,rfl⟩:=h
 let v:=u.val;let w:=u.inv
 let D:=encode d;let A:=encode x.re;let B:=encode x.im
 let C:=encode v.re;let E:=encode v.im;let N:=encode (qNR v)
 let I:=encode w.re;let J:=encode w.im
 have g:PairOne D C E I J:=(pairOneIff v w).mpr (show qMul v w=qOne from u.val_inv)
 have r:Eqv (qReRaw D C E I J) (pc 1):=lft g
 have i:Eqv (qImRaw C E I J) (pc 0):=rgt g
 have z:=checked D.pos D.neg A.pos A.neg B.pos B.neg C.pos C.neg E.pos E.neg N.pos N.neg I.pos I.neg J.pos J.neg
   (paramZero d hd) (encode_normal _) (encode_normal _) (encode_normal _) (encode_normal _) (encode_normal _) (encode_normal _) (normGraph v)
   (encode_normal _) (encode_normal _) r i
 have e:decode (qN D (qReRaw D A B C E) (qImRaw A B C E))=decode (qN D A B):=(eqv_iff _ _).mp z
 simp only [D,A,B,C,E,qN,qReRaw,qImRaw,rawAdd_correct,rawMul_correct,rawNeg_correct,decode_encode] at e
 exact e.symm
end Peanlib.QuadNormAssociatedRecovered
#print axioms Peanlib.QuadNormAssociatedRecovered.checked
#print axioms Peanlib.QuadNormAssociatedRecovered.exactAssociated
