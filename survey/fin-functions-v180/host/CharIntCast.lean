import CharCastExact
import IntCongrBridge
namespace Peanlib.CharIntCast
open Peanlib.Compare Peanlib.CharCastMod Peanlib.CharCastExact Peanlib.SignedEncoding Peanlib.SignedCongr
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def gZero {R:Type u}[g:AddGroupWithOne R]:R := g.toAddMonoidWithOne.toAddMonoid.toAddZeroClass.toAddZero.toZero.zero

def gNeg {R:Type u}[g:AddGroupWithOne R](x:R):R := g.toAddGroup.toSubNegMonoid.toNeg.neg x

theorem castPos {R:Type u}[AddGroupWithOne R](n:Nat) : ((Int.ofNat n):R)=(n:R) := AddGroupWithOne.intCast_ofNat n
theorem castNeg {R:Type u}[AddGroupWithOne R](n:Nat) : ((Int.negSucc n):R)=gNeg ((n+1:Nat):R) := AddGroupWithOne.intCast_negSucc n

theorem negAddCF {R:Type u}[g:AddGroupWithOne R](x:R) : gNeg x+x=gZero := @AddGroup.neg_add_cancel R g.toAddGroup x
theorem negNegCF {R:Type u}[g:AddGroupWithOne R](x:R) : gNeg (gNeg x)=x := by
  letI : Neg R := g.toAddGroup.toSubNegMonoid.toNeg
  exact neg_neg x
theorem addNegCF {R:Type u}[g:AddGroupWithOne R](x:R) : x+gNeg x=gZero :=
  (congrArg (·+gNeg x) (negNegCF x)).symm.trans (negAddCF (gNeg x))
theorem negZeroCF {R:Type u}[g:AddGroupWithOne R] : gNeg (gZero (R:=R))=gZero :=
  (add_zero (gNeg (gZero (R:=R)))).symm.trans (negAddCF (gZero (R:=R)))
theorem negEqCF {R:Type u}[AddGroupWithOne R]{x y:R} : gNeg x=gNeg y ↔ x=y :=
  ⟨fun h=>(negNegCF x).symm.trans ((congrArg gNeg h).trans (negNegCF y)),congrArg gNeg⟩
theorem eqNegCF {R:Type u}[AddGroupWithOne R]{x y:R} : x=gNeg y ↔ x+y=gZero :=
  ⟨fun h=>(congrArg (·+y) h).trans (negAddCF y),fun h=>add_right_cancel (h.trans (negAddCF y).symm)⟩
theorem negEqSumCF {R:Type u}[AddGroupWithOne R]{x y:R} : gNeg x=y ↔ x+y=gZero :=
  ⟨fun h=>(congrArg (x+·) h.symm).trans (addNegCF x),fun h=>(add_left_cancel (h.trans (addNegCF x).symm)).symm⟩

theorem natCongrMod (p:Nat)(a b:Code) : natCongr p a b ↔ (a.pos+b.neg)%p=(a.neg+b.pos)%p :=
  ⟨fun ⟨u,v,e⟩=>readBalanced e,fun h=>⟨_,_,writeBalanced h⟩⟩
theorem signedBalance (p:Nat)(a b:Int) : Int.ModEq (Int.ofNat p) a b ↔ ((encode a).pos+(encode b).neg)%p=((encode a).neg+(encode b).pos)%p :=
  (modEqOrdinary (Int.ofNat p) a b).symm.trans (natCongrMod p (encode a) (encode b))
theorem castBalance {R:Type u}[AddGroupWithOne R](a b:Int) : (a:R)=(b:R) ↔ (((encode a).pos+(encode b).neg:Nat):R)=(((encode a).neg+(encode b).pos:Nat):R) := by
  cases a with
  | ofNat a=>
    cases b with
    | ofNat b=>change ((Int.ofNat a):R)=((Int.ofNat b):R) ↔ ((a+0:Nat):R)=((0+b:Nat):R);rw [castPos,castPos,Nat.add_zero,Nat.zero_add]
    | negSucc b=>
      change ((Int.ofNat a):R)=((Int.negSucc b):R) ↔ ((a+(b+1):Nat):R)=((0+0:Nat):R)
      rw [castPos,castNeg,castAddCF a (b+1)];change _ ↔ _=((0:Nat):R);rw [Nat.cast_zero];exact eqNegCF
  | negSucc a=>
    cases b with
    | ofNat b=>
      change ((Int.negSucc a):R)=((Int.ofNat b):R) ↔ ((0+0:Nat):R)=(((a+1)+b:Nat):R)
      rw [castNeg,castPos,castAddCF (a+1) b];change _ ↔ ((0:Nat):R)=_;rw [Nat.cast_zero];exact negEqSumCF.trans ⟨Eq.symm,Eq.symm⟩
    | negSucc b=>
      change ((Int.negSucc a):R)=((Int.negSucc b):R) ↔ ((0+(b+1):Nat):R)=(((a+1)+0:Nat):R)
      rw [castNeg,castNeg,Nat.zero_add,Nat.add_zero];exact negEqCF.trans ⟨Eq.symm,Eq.symm⟩

theorem exact_intCast_eq_intCast (R:Type u)[AddGroupWithOne R](p:Nat)[CharP R p]{a b:Int} : (a:R)=(b:R) ↔ a%(Int.ofNat p)=b%(Int.ofNat p) :=
  (castBalance a b).trans ((exact_natCast_eq_natCast R p).trans (signedBalance p a b).symm)

theorem signedDvdMag (p:Nat)(a:Int) : (Int.ofNat p)∣a ↔ p∣a.natAbs := by
  have h:=rawDvd (natCode p) (encode a)
  rw [natCode_correct,decode_encode] at h
  have good:=h.symm.trans ((rawNatural p (encode a) (natCode 0)).trans (natCongrMod p (encode a) (natCode 0)))
  cases a with
  | ofNat a=>
    change _ ↔ p∣a
    change _ ↔ (a+0)%p=(0+0)%p at good
    rw [Nat.add_zero] at good
    exact good.trans (zeroPA p a)
  | negSucc a=>
    change _ ↔ p∣(a+1)
    change _ ↔ (0+0)%p=((a+1)+0)%p at good
    rw [Nat.add_zero] at good
    exact good.trans ((⟨Eq.symm,Eq.symm⟩ : 0%p=(a+1)%p ↔ (a+1)%p=0%p).trans (zeroPA p (a+1)))

theorem exact_intCast_eq_zero_iff (R:Type u)[AddGroupWithOne R](p:Nat)[CharP R p](a:Int) : (a:R)=gZero ↔ (Int.ofNat p)∣a := by
  refine (?_ : (a:R)=gZero ↔ p∣a.natAbs).trans (signedDvdMag p a).symm
  cases a with
  | ofNat a=>rw [castPos];exact CharP.cast_eq_zero_iff R p a
  | negSucc a=>
    rw [castNeg,←(negZeroCF (R:=R))]
    exact negEqCF.trans (CharP.cast_eq_zero_iff R p (a+1))

theorem exact_intCast_eq_intCast_mod (R:Type u)[AddGroupWithOne R](p:Nat)[CharP R p]{a:Int} : (a:R)=((a%(Int.ofNat p)):R) := by
  apply (exact_intCast_eq_intCast R p).mpr
  cases p with
  | zero=>exact congrArg (·%(Int.ofNat 0)) (remZero a (Int.ofNat 0) rfl).symm
  | succ p=>
    obtain ⟨r,er,_,hr⟩:=remRep a (Int.ofNat p.succ) (Nat.succ_pos p)
    exact Eq.mpr (congrArg (fun z:Int=>a%(Int.ofNat p.succ)=z%(Int.ofNat p.succ)) er) ((modEqOrdinary (Int.ofNat p.succ) a (Int.ofNat r)).mp hr)

theorem intNatLt {a b:Nat}(h:Int.lt (Int.ofNat a) (Int.ofNat b)) : a<b := by
  have h0:=h
  have e:decode (encode (Int.ofNat a))<decode (encode (Int.ofNat b)):= (decode_encode (Int.ofNat a)).symm ▸ ((decode_encode (Int.ofNat b)).symm ▸ h0)
  have k: (a+0)<(0+b):=(rawLtIff _ _).mpr e
  exact (Nat.add_zero a) ▸ ((Nat.zero_add b) ▸ k)
theorem intNegLeImpossible (a:Nat)(h:Int.le (Int.ofNat 0) (Int.negSucc a)) : False := by
  have e:decode (encode (Int.ofNat 0))≤decode (encode (Int.negSucc a)):=(decode_encode (Int.ofNat 0)).symm ▸ ((decode_encode (Int.negSucc a)).symm ▸ h)
  have k:0+(a+1)≤0+0:=(Peanlib.SignedEncoding.le_iff _ _).mpr e
  rw [Nat.zero_add] at k
  exact Nat.not_succ_le_zero _ k
theorem exact_intCast_injOn_Ico (R:Type u)[AddGroupWithOne R](p:Nat)[CharP R p][IsRightCancelAdd R] : ∀ ⦃a:Int⦄, (Int.le (Int.ofNat 0) a ∧ Int.lt a (Int.ofNat p))→∀ ⦃b:Int⦄,(Int.le (Int.ofNat 0) b ∧ Int.lt b (Int.ofNat p))→(a:R)=(b:R)→a=b := by
  intro a ha b hb h
  cases a with
  | negSucc a=>exact False.elim (intNegLeImpossible a ha.1)
  | ofNat a=>
    cases b with
    | negSucc b=>exact False.elim (intNegLeImpossible b hb.1)
    | ofNat b=>
      have hcast:(a:R)=(b:R):=(castPos a).symm.trans (h.trans (castPos b))
      exact congrArg Int.ofNat (exact_natCast_injOn_Iio R p (intNatLt ha.2) (intNatLt hb.2) hcast)
end Peanlib.CharIntCast
#print axioms Peanlib.CharIntCast.exact_intCast_eq_intCast
#print axioms Peanlib.CharIntCast.exact_intCast_eq_zero_iff
#print axioms Peanlib.CharIntCast.exact_intCast_eq_intCast_mod
#print axioms Peanlib.CharIntCast.exact_intCast_injOn_Ico

#print axioms Peanlib.CharIntCast.signedDvdMag
#print axioms Peanlib.CharIntCast.negEqCF
#print axioms Peanlib.CharIntCast.castNeg
#print axioms Peanlib.CharIntCast.negZeroCF



