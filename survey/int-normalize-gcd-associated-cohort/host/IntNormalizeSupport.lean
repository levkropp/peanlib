import Mathlib.Algebra.GCDMonoid.Nat
import IntNegPowSupport
namespace Peanlib.IntNormalize
open Peanlib.IntNegPow Peanlib.IntUnit Peanlib.IntParity Peanlib.IntXgcd Peanlib.IntSqrt Peanlib.SignedBits Peanlib.SignedDiv Peanlib.SignedMagnitude Peanlib.ZModInt Peanlib.Compare
def normI (z:Int) : iu := if 0≤z then uOne else uNegOne
def normalizeI (z:Int) : Int := z*uVal (normI z)
theorem normUnitCF (S:NatSplitCert) (C:XgcdStepCert) (z:Int) : normI z=(if 0≤z then uOne else uNegOne) := by
  cases unitsOneOrCF S C (normI z) with
  | inl e=>exact e.trans e.symm
  | inr e=>exact e.trans e.symm
theorem normNonnegCF (S:NatSplitCert) (C:XgcdStepCert) {z:Int} (h:0≤z) : normalizeI z=z := by
  unfold normalizeI
  rw [normUnitCF S C,if_pos h]
  exact intMulOneCF z
theorem normNonposCF (S:NatSplitCert) (C:XgcdStepCert) {z:Int} (h:z≤0) : normalizeI z=-z := by
  cases z with
  | ofNat n=>
    cases n with
    | zero=>rfl
    | succ n=>change (Int.negSucc n).NonNeg at h;cases h
  | negSucc n=>
    unfold normalizeI
    rw [normUnitCF S C,if_neg (Peanlib.IntFib.negSuccNonnegFalse n)]
    exact intMulNegOneCF _
theorem normNatCF (S:NatSplitCert) (C:XgcdStepCert) (n:Nat) : normalizeI (Int.ofNat n)=Int.ofNat n :=
  normNonnegCF S C (Int.NonNeg.mk n)
theorem normAbsCF (S:NatSplitCert) (C:XgcdStepCert) (z:Int) : iAbs z=normalizeI z := by
  rw [absMagCF]
  cases z with
  | ofNat n=>exact (normNatCF S C n).symm
  | negSucc n=>
    exact (normNonposCF S C (show Int.negSucc n≤0 from Int.NonNeg.mk (0+n.succ))).symm
theorem nonnegNormCF (S:NatSplitCert) (C:XgcdStepCert) {z:Int} (h:normalizeI z=z) : 0≤z := by
  have e:Int.ofNat z.natAbs=z:=(absMagCF z).symm.trans ((normAbsCF S C z).trans h)
  exact e ▸ (Int.NonNeg.mk z.natAbs)
theorem normIffNonnegCF (S:NatSplitCert) (C:XgcdStepCert) (z:Int) : normalizeI z=z↔0≤z :=
  ⟨nonnegNormCF S C,normNonnegCF S C⟩
theorem assocNonnegEqCF (S:NatSplitCert) (C:XgcdStepCert) {a b:Int} (h:associatedI a b) (ha:0≤a) (hb:0≤b) : a=b :=
  (Peanlib.SignedEncoding.natAbs_cast_nonneg_cf ha).symm.trans ((congrArg Int.ofNat ((associatedMagEqCF S C a b).mpr h)).trans (Peanlib.SignedEncoding.natAbs_cast_nonneg_cf hb))
theorem existsUnitAbsCF (S:NatSplitCert) (C:XgcdStepCert) (a:Int) : ∃ u:Int, iUnit u ∧ Int.ofNat a.natAbs=u*a := by
  cases a with
  | ofNat a=>
    refine ⟨1,(signUnitCF S C 1).mpr (Or.inl rfl),?_⟩
    exact (congrArg Int.ofNat (Nat.one_mul a)).symm
  | negSucc a=>
    refine ⟨-1,(signUnitCF S C (-1)).mpr (Or.inr rfl),?_⟩
    change Int.ofNat a.succ=Int.ofNat (1*a.succ)
    exact (congrArg Int.ofNat (Nat.one_mul a.succ)).symm
theorem assocNatAbsCF (S:NatSplitCert) (C:XgcdStepCert) (a:Int) : associatedI a (Int.ofNat a.natAbs) :=
  (associatedMagEqCF S C _ _).mp rfl
theorem natAbsSignIffCF (a b:Int) : a.natAbs=b.natAbs↔a=b∨a=-b := by
  constructor
  · intro h
    cases a with
    | ofNat a=>cases b with
      | ofNat b=>exact Or.inl (congrArg Int.ofNat h)
      | negSucc b=>exact Or.inr (congrArg Int.ofNat h)
    | negSucc a=>cases b with
      | ofNat b=>exact Or.inr (congrArg Int.negOfNat h)
      | negSucc b=>exact Or.inl (congrArg Int.negSucc (Nat.succ.inj h))
  · intro h
    exact h.elim (congrArg Int.natAbs) (fun e=>(congrArg Int.natAbs e).trans (Peanlib.IntUnit.intNatAbsNegCF _))
theorem assocIffSignCF (S:NatSplitCert) (C:XgcdStepCert) (a b:Int) : associatedI a b↔a=b∨a=-b :=
  (associatedMagEqCF S C _ _).symm.trans (natAbsSignIffCF _ _)
def gcdN (a b:Int) : Int := Int.ofNat (Int.gcd a b)
def lcmN (a b:Int) : Int := Int.ofNat (Int.lcm a b)
def nExCF (P:Nat→Prop) : Prop := (∀ n:Nat,P n→False)→False
def GcdTotal : Prop := ∀ a b:Nat,nExCF (Peanlib.IntXgcd.gcdGraph a b)
def LcmG (a b l:Nat) := nPair (nDvd a l) (nPair (nDvd b l) (∀ d,nDvd a d→nDvd b d→nDvd l d))
def LcmTotal : Prop := ∀ a b:Nat,nExCF (LcmG a b)
theorem gcdTotalRealCF (H:GcdTotal) (a b:Nat) : Peanlib.IntXgcd.gcdGraph a b (Nat.gcd a b) := by
  intro h
  apply H a b
  intro g hg
  have e:g=Nat.gcd a b:=(nGcdIff _ _ _).mp hg
  subst g
  exact hg h
theorem lcmTotalRealCF (H:LcmTotal) (a b:Nat) : LcmG a b (Nat.lcm a b) := by
  intro h
  apply H a b
  intro l hl
  have e:l=Nat.lcm a b:=(nLcmIff _ _ _).mp hl
  subst l
  exact hl h
theorem gcdNativeCF (H:GcdTotal) (a b:Int) : Int.gcd a b=Nat.gcd a.natAbs b.natAbs :=
  (nGcdIff _ _ _).mp (gcdTotalRealCF H _ _)
theorem gcdCastCF (H:GcdTotal) (a b:Int) : Int.ofNat (Int.gcd a b)=gcdN a b :=
  congrArg Int.ofNat (gcdNativeCF H a b)
theorem lcmCastCF (H:LcmTotal) (a b:Int) : Int.ofNat (Int.lcm a b)=lcmN a b :=
  congrArg Int.ofNat ((nLcmIff _ _ _).mp (lcmTotalRealCF H _ _))
theorem gcdAbsCF (H:GcdTotal) (a b:Int) : (gcdN a b).natAbs=Int.gcd a b :=
  (gcdNativeCF H a b).symm
theorem lcmAbsCF (H:LcmTotal) (a b:Int) : (lcmN a b).natAbs=Int.lcm a b :=
  ((nLcmIff _ _ _).mp (lcmTotalRealCF H _ _)).symm
theorem gcdNonnegCF (H:GcdTotal) (a b:Int) : 0≤gcdN a b :=
  Eq.mp (congrArg (fun v:Nat=>0≤Int.ofNat v) (gcdAbsCF H a b).symm) (Int.NonNeg.mk (Int.gcd a b))
theorem lcmNonnegCF (H:LcmTotal) (a b:Int) : 0≤lcmN a b :=
  Eq.mp (congrArg (fun v:Nat=>0≤Int.ofNat v) (lcmAbsCF H a b).symm) (Int.NonNeg.mk (Int.lcm a b))
end Peanlib.IntNormalize
#print axioms Peanlib.IntNormalize.normUnitCF
#print axioms Peanlib.IntNormalize.normAbsCF
#print axioms Peanlib.IntNormalize.normIffNonnegCF
#print axioms Peanlib.IntNormalize.assocNonnegEqCF
#print axioms Peanlib.IntNormalize.existsUnitAbsCF
#print axioms Peanlib.IntNormalize.assocIffSignCF
#print axioms Peanlib.IntNormalize.gcdNonnegCF
#print axioms Peanlib.IntNormalize.lcmNonnegCF
