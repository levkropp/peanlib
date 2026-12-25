import Mathlib.Algebra.Ring.NegOnePow
import IntParitySupport
namespace Peanlib.IntNegPow
open Peanlib.IntParity Peanlib.IntFib Peanlib.IntFibRec Peanlib.IntUnit Peanlib.ZModInt Peanlib.ZModBridge Peanlib.SignedBits Peanlib.SignedDiv Peanlib.IntSqrt
theorem unitMagCF (S:NatSplitCert) (C:XgcdStepCert) (u:iu) : (uVal u).natAbs=1 :=
  (intUnitMagCF S C _).mp ⟨u,rfl⟩
theorem unitValIffCF {u v:iu} : u=v↔uVal u=uVal v :=
  ⟨congrArg uVal,unitExtCF⟩
theorem signUnitCF (S:NatSplitCert) (C:XgcdStepCert) (a:Int) : iUnit a↔a=1∨a=-1 :=
  ⟨intUnitSignCF S C,fun h=>h.elim (fun e=>e.symm ▸ (show iUnit 1 from ⟨uOne,rfl⟩)) (fun e=>e.symm ▸ (show iUnit (-1) from ⟨uNegOne,rfl⟩))⟩
theorem twoUnitsNeCF (S:NatSplitCert) (C:XgcdStepCert) {a b:Int} (ha:iUnit a) (hb:iUnit b) : a≠b↔a=-b := by
  cases intUnitSignCF S C ha with
  | inl e=>subst a;cases intUnitSignCF S C hb <;> rename_i h <;> subst b <;> decide
  | inr e=>subst a;cases intUnitSignCF S C hb <;> rename_i h <;> subst b <;> decide
theorem twoUnitsOrCF (S:NatSplitCert) (C:XgcdStepCert) {a b:Int} (ha:iUnit a) (hb:iUnit b) : a=b∨a=-b := by
  by_cases h:a=b
  · exact Or.inl h
  · exact Or.inr ((twoUnitsNeCF S C ha hb).mp h)
theorem unitOfNatCF (S:NatSplitCert) (C:XgcdStepCert) (n:Nat) : iUnit (Int.ofNat n)↔znatUnit n :=
  (intUnitMagCF S C (Int.ofNat n)).trans (znatUnitOneCF n).symm
theorem intUnitMulSelfCF (S:NatSplitCert) (C:XgcdStepCert) {a:Int} (h:iUnit a) : a*a=1 := by
  cases intUnitSignCF S C h with
  | inl e=>rw [e];rfl
  | inr e=>rw [e];rfl
theorem unitAddPermutationCF (S:NatSplitCert) (C:XgcdStepCert) {a b c d:Int}
    (ha:iUnit a) (hb:iUnit b) (hc:iUnit c) (hd:iUnit d) : a+b=c+d↔(a=c∧b=d)∨(a=d∧b=c) := by
  rcases intUnitSignCF S C ha with e|e <;> subst a <;>
   rcases intUnitSignCF S C hb with e|e <;> subst b <;>
   rcases intUnitSignCF S C hc with e|e <;> subst c <;>
   rcases intUnitSignCF S C hd with e|e <;> subst d <;> decide
theorem unitNegInvCF (S:NatSplitCert) (C:XgcdStepCert) (u:iu) : (-uVal u)*(-uInvVal u)=1 := by
  rw [unitInvValCF S C u]
  cases unitValSignCF S C u with
  | inl e=>rw [e];rfl
  | inr e=>rw [e];rfl
def uNeg (u:iu) : iu :=
  ⟨-uVal u,-uInvVal u,unitNegInvCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zxgcd_auto_458331cfd9516096.exportedNegative u,
    (intMulCommXCF _ _).trans (unitNegInvCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zxgcd_auto_458331cfd9516096.exportedNegative u)⟩
theorem unitsOneOrCF (S:NatSplitCert) (C:XgcdStepCert) (u:iu) : u=uOne∨u=uNegOne :=
  (unitValSignCF S C u).elim (fun e=>Or.inl (unitExtCF e)) (fun e=>Or.inr (unitExtCF e))
theorem unitsNeNegCF (S:NatSplitCert) (C:XgcdStepCert) (u v:iu) : u≠v↔u=uNeg v :=
  (iffNotCF unitValIffCF).trans ((twoUnitsNeCF S C (show iUnit (uVal u) from ⟨u,rfl⟩) (show iUnit (uVal v) from ⟨v,rfl⟩)).trans ⟨fun h=>unitExtCF (show uVal u=uVal (uNeg v) from h),fun h=>congrArg uVal h⟩)
def uZPow (u:iu) (z:Int) : iu :=
  match z with
  | .ofNat n=>uPow u n
  | .negSucc n=>uInv (uPow u n.succ)
def negPow (z:Int) : iu := uZPow uNegOne z
theorem negPowValCF (z:Int) : uVal (negPow z)=Int.pow (-1) z.natAbs := by cases z <;> rfl
theorem negPowEvenCF (H:NatParityCert) (z:Int) (h:Even z) : negPow z=uOne := by
  apply unitExtCF
  rw [negPowValCF]
  have e:z.natAbs%2=0:=(natEvenModCF _).mp ((evenAbsCF H z).mpr h)
  change (if z.natAbs%2=0 then Int.ofNat (Nat.pow 1 z.natAbs) else Int.negOfNat (Nat.pow 1 z.natAbs))=1
  rw [if_pos e,show Nat.pow 1 z.natAbs=1 from Nat.one_pow _];rfl
theorem negPowOddCF (H:NatParityCert) (z:Int) (h:iOdd z) : negPow z=uNegOne := by
  apply unitExtCF
  rw [negPowValCF]
  have e:z.natAbs%2=1:=(natOddModCF _).mp ((oddAbsCF H z).mpr h)
  change (if z.natAbs%2=0 then Int.ofNat (Nat.pow 1 z.natAbs) else Int.negOfNat (Nat.pow 1 z.natAbs))=(-1:Int)
  have hn:z.natAbs%2≠0:=fun g=>Nat.noConfusion (e.symm.trans g)
  rw [if_neg hn,show Nat.pow 1 z.natAbs=1 from Nat.one_pow _];rfl
theorem negPowZeroCF (H:NatParityCert) : negPow 0=uOne := negPowEvenCF H 0 ((evenIffViaCF H _).mpr rfl)
theorem negPowOneCF (H:NatParityCert) : negPow 1=uNegOne := negPowOddCF H 1 ((oddIffViaCF H _).mpr rfl)
theorem negPowAddCF (H:NatParityCert) (a b:Int) : negPow (a+b)=uMul (negPow a) (negPow b) := by
  cases evenOrOddCF H a with
  | inl ea=>cases evenOrOddCF H b with
    | inl eb=>rw [negPowEvenCF H a ea,negPowEvenCF H b eb,negPowEvenCF H _ ((evenAddCF H a b).mpr ⟨fun _=>eb,fun _=>ea⟩)];apply unitExtCF;rfl
    | inr ob=>rw [negPowEvenCF H a ea,negPowOddCF H b ob,negPowOddCF H _ ((oddAddRevCF H a b).mpr ⟨fun _=>ea,fun _=>ob⟩)];apply unitExtCF;rfl
  | inr oa=>cases evenOrOddCF H b with
    | inl eb=>rw [negPowOddCF H a oa,negPowEvenCF H b eb,negPowOddCF H _ ((oddAddCF H a b).mpr ⟨fun _=>eb,fun _=>oa⟩)];apply unitExtCF;rfl
    | inr ob=>rw [negPowOddCF H a oa,negPowOddCF H b ob,negPowEvenCF H _ ((evenAddOddCF H a b).mpr ⟨fun _=>ob,fun _=>oa⟩)];apply unitExtCF;rfl
theorem negPowSuccCF (H:NatParityCert) (z:Int) : negPow (z+1)=uNeg (negPow z) := by
  rw [negPowAddCF H,negPowOneCF H]
  apply unitExtCF
  exact intMulNegOneCF _
theorem negPowTwoMulCF (H:NatParityCert) (z:Int) : negPow (2*z)=uOne :=
  negPowEvenCF H _ ⟨z,twoMulCF z⟩
theorem negPowOddFormCF (H:NatParityCert) (z:Int) : negPow (2*z+1)=uNegOne :=
  negPowOddCF H _ ⟨z,rfl⟩
theorem negPowEqOneCF (H:NatParityCert) (z:Int) : negPow z=uOne↔Even z := by
  constructor
  · intro h
    cases evenOrOddCF H z with
    | inl he=>exact he
    | inr ho=>
      have eq:=congrArg uVal ((negPowOddCF H z ho).symm.trans h)
      change (-1:Int)=1 at eq;cases eq
  · exact negPowEvenCF H z
theorem negPowEqNegOneCF (H:NatParityCert) (z:Int) : negPow z=uNegOne↔iOdd z := by
  constructor
  · intro h
    cases evenOrOddCF H z with
    | inl he=>
      have eq:=congrArg uVal ((negPowEvenCF H z he).symm.trans h)
      change (1:Int)=-1 at eq;cases eq
    | inr ho=>exact ho
  · exact negPowOddCF H z
theorem negPowAbsValCF (S:NatSplitCert) (C:XgcdStepCert) (z:Int) : iAbs (uVal (negPow z))=1 :=
  (intUnitAbsCF S C _).mp ⟨negPow z,rfl⟩
theorem negPowNegCF (H:NatParityCert) (z:Int) : negPow (-z)=negPow z := by
  cases evenOrOddCF H z with
  | inl e=>rw [negPowEvenCF H z e,negPowEvenCF H _ ((evenNegCF z).mpr e)]
  | inr e=>rw [negPowOddCF H z e,negPowOddCF H _ ((oddNegCF H z).mpr e)]
theorem negPowAbsCF (H:NatParityCert) (z:Int) : negPow (iAbs z)=negPow z := by
  rw [absMagCF]
  cases z with
  | ofNat n=>rfl
  | negSucc n=>exact negPowNegCF H (Int.negSucc n)
theorem negPowSubCF (H:NatParityCert) (a b:Int) : negPow (a-b)=uMul (negPow a) (negPow b) := by
  rw [Int.sub_eq_add_neg,negPowAddCF H,negPowNegCF H]
theorem negPowEqIffCF (H:NatParityCert) (a b:Int) : negPow a=negPow b↔Even (a-b) := by
  cases evenOrOddCF H b with
  | inl eb=>
    have eq: negPow b=uOne:=negPowEvenCF H b eb
    exact ((iff_of_eq (congrArg (fun x:iu=>negPow a=x) eq)).trans (negPowEqOneCF H a)).trans ((evenSubCF H a b).symm.trans Iff.rfl |>.symm |>.trans (show (Even a↔Even b)↔Even a from ⟨fun h=>h.mpr eb,fun h=>⟨fun _=>eb,fun _=>h⟩⟩)).symm
  | inr ob=>
    have eq:negPow b=uNegOne:=negPowOddCF H b ob
    exact ((iff_of_eq (congrArg (fun x:iu=>negPow a=x) eq)).trans (negPowEqNegOneCF H a)).trans ((show (iOdd a↔iOdd b)↔iOdd a from ⟨fun h=>h.mpr ob,fun h=>⟨fun _=>ob,fun _=>h⟩⟩).symm.trans (evenSubOddCF H a b).symm)
theorem negPowMulSelfCF (H:NatParityCert) (z:Int) : negPow (z*z)=negPow z := by
  cases evenOrOddCF H z with
  | inl e=>rw [negPowEvenCF H z e,negPowEvenCF H _ ((evenMulCF H z z).mpr (Or.inl e))]
  | inr o=>rw [negPowOddCF H z o,negPowOddCF H _ ((oddMulCF H z z).mpr ⟨o,o⟩)]
theorem negPowNatCastCF (H:NatParityCert) (n:Nat) : uVal (negPow (Int.ofNat n))=Int.pow (-1) n := by
  cases evenOrOddCF H (Int.ofNat n) with
  | inl e=>
    rw [negPowEvenCF H _ e]
    change (1:Int)=(if n%2=0 then Int.ofNat (Nat.pow 1 n) else Int.negOfNat (Nat.pow 1 n))
    rw [if_pos ((natEvenModCF n).mp ((evenCastCF H n).mp e)),show Nat.pow 1 n=1 from Nat.one_pow _]
    rfl
  | inr e=>
    rw [negPowOddCF H _ e]
    change (-1:Int)=(if n%2=0 then Int.ofNat (Nat.pow 1 n) else Int.negOfNat (Nat.pow 1 n))
    have eq:n%2=1:=(natOddModCF n).mp ((oddCastCF H n).mp e)
    rw [if_neg (show n%2≠0 from fun e=>Nat.noConfusion (eq.symm.trans e)),show Nat.pow 1 n=1 from Nat.one_pow _]
    rfl
theorem negPowDefCF (H:NatParityCert) (z:Int) : negPow z=uZPow uNegOne z := by
  cases evenOrOddCF H z with
  | inl e=>exact (negPowEvenCF H z e).trans (negPowEvenCF H z e).symm
  | inr e=>exact (negPowOddCF H z e).trans (negPowOddCF H z e).symm
end Peanlib.IntNegPow
#print axioms Peanlib.IntNegPow.unitMagCF
#print axioms Peanlib.IntNegPow.unitAddPermutationCF
#print axioms Peanlib.IntNegPow.uNeg
#print axioms Peanlib.IntNegPow.negPow
#print axioms Peanlib.IntNegPow.negPowAddCF
#print axioms Peanlib.IntNegPow.negPowEqIffCF
#print axioms Peanlib.IntNegPow.negPowMulSelfCF
