import Replay
import CleanIntRing
import IntDivGraph
namespace Peanlib.CloudIntExactDiv
open Peanlib.Compare Peanlib.SignedEncoding Peanlib.SignedClassHost Peanlib.SignedDiv
theorem exact : @MulDivCancelClass Int Peanlib.CleanIntRing.monoidZero Int.instDiv where
 mul_div_cancel a b hb := by
  let x:=encode a
  let y:=encode b
  have hx:decode x=a:=decode_encode a
  have hy:decode y=b:=decode_encode b
  have hn : ¬Eqv y (natCode 0) := fun e=>hb (hy.symm.trans (((eqv_iff _ _).mp e).trans (natCode_correct 0)))
  have g:=Replay.exportedNegative x.pos x.neg y.pos y.neg (encode_normal b) hn
  have hr0: (0:Int)≤0 := Decidable.byContradiction (fun no=>g (fun l _=>no ((sLeIff (natCode 0) (natCode 0)).mp l)))
  have hbnd : (0:Int)<(b.natAbs:Int) := by
   have hp:0<y.pos+y.neg := Decidable.byContradiction (fun no=>g (fun _ rest=>rest (fun l _=>no ((nleIff _ _).mp l))))
   have hmag:=natAbs_correct y (encode_normal b)
   rw [hy] at hmag
   have p:=ltBridge (natCode 0) (natCode (y.pos+y.neg)) (natCode_correct 0) (natCode_correct _)
   have hpos : Int.ofNat 0 < Int.ofNat (y.pos+y.neg) := p.mp (by change nle (0+0).succ (0+(y.pos+y.neg)); exact (Nat.zero_add (y.pos+y.neg)).symm ▸ (nleIff 1 (y.pos+y.neg)).mpr hp)
   exact Eq.mp (congrArg (fun t:Int=>Int.lt (Int.ofNat 0) t) (congrArg Int.ofNat hmag).symm) hpos
  have he : Eqv (rawMul x y) (rawAdd (natCode 0) (rawMul y x)) := (eqv_iff _ _).mpr (Decidable.byContradiction (fun no=>g (fun _ rest=>rest (fun _ e=>no ((eqv_iff _ _).mp e)))))
  have decomp: a*b=0+b*a := by
   have h:decode (rawMul x y)=decode (rawAdd (natCode 0) (rawMul y x)) := (eqv_iff _ _).mp he
   rw [rawMul_correct,rawAdd_correct,rawMul_correct,natCode_correct,hx,hy] at h
   exact h
  exact (quotientRemainderUnique hb decomp hr0 hbnd).1.symm
#print axioms exact
end Peanlib.CloudIntExactDiv
