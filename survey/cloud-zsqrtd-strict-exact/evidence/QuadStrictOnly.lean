import QuadRingNative
import QuadOrderedOnly
import ZsqrtdAntiReplay
import ZsqrtdStrictExact
namespace Peanlib.QuadClassRing
open Peanlib.ZsqrtdMulSupport
set_option warn.classDefReducibility false
set_option linter.style.haveILetI false
theorem qNonnegAnti {d:Nat}[Zsqrtd.Nonsquare d](z:Zsqrtd (Int.ofNat d))(h:Zsqrtd.Nonneg z)(k:Zsqrtd.Nonneg (qNeg z)):z=qZero := by
 let A:=Peanlib.SignedEncoding.encode z.re
 let B:=Peanlib.SignedEncoding.encode z.im
 have p:NG d 1 A B := (graphIff d 1 z.re z.im).mpr h
 have q := (graphIff d 1 (-z.re) (-z.im)).mpr k
 rw [Peanlib.ZsqrtdStrictExact.encNeg,Peanlib.ZsqrtdStrictExact.encNeg] at q
 have H:=ZsqrtdAntiReplay.exportedNegative d A.pos A.neg B.pos B.neg (Zsqrtd.Nonsquare.ns d) p q
 obtain ⟨r,s,u,v⟩ := (Peanlib.Compare.nAndIff Iff.rfl (Peanlib.Compare.nAndIff Iff.rfl (Peanlib.Compare.nAndIff Iff.rfl Iff.rfl))).mp H
 apply ext
 · change z.re=0
   rw [←Peanlib.SignedEncoding.decode_encode z.re]
   change Peanlib.SignedEncoding.decode A=0
   have ea:A=⟨0,0⟩ := congrArg₂ Peanlib.SignedEncoding.Code.mk r s
   exact (congrArg Peanlib.SignedEncoding.decode ea).trans rfl
 · change z.im=0
   rw [←Peanlib.SignedEncoding.decode_encode z.im]
   change Peanlib.SignedEncoding.decode B=0
   have eb:B=⟨0,0⟩ := congrArg₂ Peanlib.SignedEncoding.Code.mk u v
   exact (congrArg Peanlib.SignedEncoding.decode eb).trans rfl
theorem qLeAnti {d:Nat}[Zsqrtd.Nonsquare d](a b:Zsqrtd (Int.ofNat d))(ab:qLe a b)(ba:qLe b a):a=b := by
 apply qSubZeroEq
 apply qNonnegAnti (qSub a b) ba
 rw [qNegSubSwap]
 exact ab
def qPartialOrder (d:Nat)[Zsqrtd.Nonsquare d]:PartialOrder (Zsqrtd (Int.ofNat d)) where
 le := qLe
 lt := qLt
 le_refl := qLeRefl
 le_trans := qLeTrans
 le_antisymm := qLeAnti
 lt_iff_le_not_ge := qLtIff
theorem qZeroLEOne {d:Nat}[Zsqrtd.Nonsquare d] : @ZeroLEOneClass (Zsqrtd (Int.ofNat d)) ⟨qZero⟩ ⟨qOne⟩ (qPartialOrder d).toLE :=
 @ZeroLEOneClass.mk _ ⟨qZero⟩ ⟨qOne⟩ (qPartialOrder d).toLE (Peanlib.QuadScalarClasses.exactPositiveOne (d:=d))
theorem qStrictMul {d:Nat}[Zsqrtd.Nonsquare d](a b c:Zsqrtd (Int.ofNat d))(h:qLt a b)(hc:qLt qZero c):qLt (qMul c a) (qMul c b) := by
 have g:qLt qZero (qSub b a) := by
  intro h0
  change Zsqrtd.Nonneg (qSub qZero (qSub b a)) at h0
  have e:qSub qZero (qSub b a)=qSub a b := by
   change qAdd qZero (qNeg (qSub b a))=qSub a b
   rw [qZeroAdd,qNegSubSwap]
  change Zsqrtd.Nonneg (qSub a b) → False at h
  rw [e] at h0
  exact h h0
 have k:=Peanlib.ZsqrtdStrictExact.exactStrict c (qSub b a) hc g
 intro hc'
 change Zsqrtd.Nonneg (qSub (qMul c a) (qMul c b)) at hc'
 apply k
 change Zsqrtd.Nonneg (qSub qZero (qMul c (qSub b a)))
 change Zsqrtd.Nonneg (qAdd qZero (qNeg (qMul c (qSub b a))))
 rw [qZeroAdd,qMulSub,qNegSubSwap]
 exact hc'
theorem exactStrict {d:Nat}[Zsqrtd.Nonsquare d] : @IsStrictOrderedRing (Zsqrtd (Int.ofNat d)) (qSemiring (Int.ofNat d)) (qPartialOrder d) := by
 letI : Semiring (Zsqrtd (Int.ofNat d)) := qSemiring (Int.ofNat d)
 letI : PartialOrder (Zsqrtd (Int.ofNat d)) := qPartialOrder d
 refine {__ := exactOrdered,__ := Peanlib.QuadScalarClasses.exactNontriv,__ := qZeroLEOne,le_of_add_le_add_left := ?_,le_of_add_le_add_right := ?_,mul_lt_mul_of_pos_left := ?_,mul_lt_mul_of_pos_right := ?_}
 · intro c a b h; exact Peanlib.QuadOrderTranslationRecovered.exactCancel a b c h
 · intro c a b h
   change qLe (qAdd a c) (qAdd b c) at h
   rw [qAddComm a c,qAddComm b c] at h
   exact Peanlib.QuadOrderTranslationRecovered.exactCancel a b c h
 · intro c hc a b h; exact qStrictMul a b c h hc
 · intro c hc a b h
   change qLt (qMul a c) (qMul b c)
   rw [qMulComm a c,qMulComm b c]
   exact qStrictMul a b c h hc
#print axioms qNonnegAnti
#print axioms qPartialOrder
#print axioms qStrictMul
#print axioms exactStrict
end Peanlib.QuadClassRing
