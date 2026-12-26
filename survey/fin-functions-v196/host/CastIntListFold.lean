import CastListFold
import SignedIntervalFold
open Peanlib.CastListFold Peanlib.RingRangeFold Peanlib.SignedIntervalFold
namespace Peanlib.CastIntListFold
universe u
set_option maxHeartbeats 0
local instance (priority:=10000) cleanNeg (R:Type u)[g:AddGroupWithOne R] : Neg R := g.toAddGroup.toSubNegMonoid.toNeg
local instance (priority:=10000) cleanZero (R:Type u)[g:AddGroupWithOne R] : Zero R := g.toAddMonoidWithOne.toAddMonoid.toAddZeroClass.toAddZero.toZero

theorem castPosCF {R:Type u}[AddGroupWithOne R](n:Nat) : ((Int.ofNat n):R)=(n:R) := AddGroupWithOne.intCast_ofNat n
theorem castNegCF {R:Type u}[AddGroupWithOne R](n:Nat) : ((Int.negSucc n):R)=-((n+1:Nat):R) := AddGroupWithOne.intCast_negSucc n
theorem castZeroCF {R:Type u}[AddGroupWithOne R] : ((Int.ofNat 0):R)=0 := (castPosCF 0).trans Nat.cast_zero
theorem castOneCF {R:Type u}[AddGroupWithOne R] : ((Int.ofNat 1):R)=1 := (castPosCF 1).trans Nat.cast_one

theorem subZeroCF (a b:Nat)(h:a≤b):a-b=0 := by
  induction a generalizing b with
  | zero=>exact Nat.zero_sub b
  | succ a ih=>
    cases b with
    | zero=>exact False.elim (Nat.not_succ_le_zero a h)
    | succ b=>exact (Nat.succ_sub_succ_eq_sub a b).trans (ih b (Nat.le_of_succ_le_succ h))

theorem addNegCancelCF {R:Type u}[g:AddGroupWithOne R](x:R):x+(-x)=0 := by
  have h: -(-x)=x := neg_neg x
  exact (congrArg (·+(-x)) h).symm.trans (@AddGroup.neg_add_cancel R g.toAddGroup (-x))
theorem cancelRightCF {R:Type u}[AddGroupWithOne R](x y z:R)(h:x+z=y+z):x=y := by
  have hr(t:R):(t+z)+(-z)=t := (add_assoc _ _ _).trans ((congrArg (t+·) (addNegCancelCF z)).trans (add_zero t))
  exact (hr x).symm.trans ((congrArg (·+(-z)) h).trans (hr y))
theorem negZeroCF {R:Type u}[g:AddGroupWithOne R]: -(0:R)=0 := (add_zero (-(0:R))).symm.trans (@AddGroup.neg_add_cancel R g.toAddGroup (0:R))

theorem addNegSolveCF {R:Type u}[AddGroupWithOne R](a b c:R)(h:a+b=c):a=c+(-b) := by
  calc
    a=a+0 := (add_zero _).symm
    _=a+(b+(-b)) := congrArg (a+·) (addNegCancelCF b).symm
    _=(a+b)+(-b) := (add_assoc _ _ _).symm
    _=_ := congrArg (·+(-b)) h

theorem negLeftSolveCF {R:Type u}[AddGroupWithOne R](a b c:R)(h:a+b=c):(-a)+c=b := by
  calc
    _=(-a)+(a+b) := congrArg ((-a)+·) h.symm
    _=((-a)+a)+b := (add_assoc _ _ _).symm
    _=b := (congrArg (·+b) (neg_add_cancel a)).trans (zero_add b)

theorem natCastCommCF {R:Type u}[AddGroupWithOne R](a b:Nat) : (a:R)+(b:R)=(b:R)+(a:R) :=
  (natCastAddCF a b).symm.trans ((congrArg (fun n:Nat=>(n:R)) (Nat.add_comm a b)).trans (natCastAddCF b a))
theorem natCastCommNegCF {R:Type u}[AddGroupWithOne R](a b:Nat) : (a:R)+(-(b:R))=(-(b:R))+(a:R) := by
  apply cancelRightCF _ _ (b:R)
  calc
    ((a:R)+(-(b:R)))+(b:R)=(a:R)+((-(b:R))+(b:R)) := add_assoc _ _ _
    _=(a:R) := (congrArg ((a:R)+·) (neg_add_cancel (b:R))).trans (add_zero _)
    _=0+(a:R) := (zero_add _).symm
    _=((-(b:R))+(b:R))+(a:R) := congrArg (·+(a:R)) (neg_add_cancel (b:R)).symm
    _=(-(b:R))+((b:R)+(a:R)) := add_assoc _ _ _
    _=(-(b:R))+((a:R)+(b:R)) := congrArg ((-(b:R))+·) (natCastCommCF b a)
    _=_ := (add_assoc _ _ _).symm

theorem castDiffCF {R:Type u}[AddGroupWithOne R](a b:Nat) : ((Int.subNatNat a b):R)=(a:R)+(-(b:R)) := by
  cases Nat.lt_or_ge a b with
  | inr h=>
    have z:b-a=0:=subZeroCF b a h
    unfold Int.subNatNat
    rw [z]
    change ((Int.ofNat (a-b)):R)=_
    rw [castPosCF]
    exact addNegSolveCF ((a-b:Nat):R) (b:R) (a:R) ((natCastAddCF (a-b) b).symm.trans (congrArg (fun n:Nat=>(n:R)) (subAddCF a b h)))
  | inl h=>
    have e : (b-a)+a=b:=subAddCF b a (Nat.le_of_lt h)
    cases z:b-a with
    | zero=>
      have ea:a=b:=(Nat.zero_add a).symm.trans (z ▸ e)
      exact False.elim (Nat.lt_irrefl a (ea.symm ▸ h))
    | succ j=>
      unfold Int.subNatNat
      rw [z]
      change ((Int.negSucc j):R)=_
      rw [castNegCF]
      have ep:(j+1)+a=b:=z ▸ e
      have gp:((j+1:Nat):R)+(a:R)=(b:R):=(natCastAddCF (j+1) a).symm.trans (congrArg (fun n:Nat=>(n:R)) ep)
      exact addNegSolveCF (-((j+1:Nat):R)) (b:R) (a:R) (negLeftSolveCF _ _ _ gp)

theorem castAddIntCF {R:Type u}[AddGroupWithOne R](a b:Int): ((Int.add a b):R)=(a:R)+(b:R) := by
  cases a with
  | ofNat a=>
    cases b with
    | ofNat b=>
      change ((Int.ofNat (a+b)):R)=((Int.ofNat a):R)+((Int.ofNat b):R)
      rw [castPosCF,castPosCF,castPosCF,natCastAddCF]
    | negSucc b=>
      change ((Int.subNatNat a b.succ):R)=((Int.ofNat a):R)+((Int.negSucc b):R)
      rw [castPosCF,castNegCF,castDiffCF]
  | negSucc a=>
    cases b with
    | ofNat b=>
      change ((Int.subNatNat b a.succ):R)=((Int.negSucc a):R)+((Int.ofNat b):R)
      rw [castNegCF,castPosCF,castDiffCF]
      exact natCastCommNegCF b (a+1)
    | negSucc b=>
      change ((Int.negSucc (a+b+1)):R)=((Int.negSucc a):R)+((Int.negSucc b):R)
      rw [castNegCF,castNegCF,castNegCF]
      have e:(a+b+1)+1=(b+1)+(a+1):=by rw [Nat.add_comm (b+1) (a+1),Nat.succ_add a (b+1),Nat.add_succ];rfl
      rw [e,natCastAddCF,neg_add_rev]

theorem castNegOfNatCF {R:Type u}[AddGroupWithOne R](a:Nat): ((Int.negOfNat a):R)=-(a:R) := by
  cases a with
  | zero=>change ((Int.ofNat 0):R)=-((0:Nat):R);rw [castZeroCF,Nat.cast_zero,negZeroCF]
  | succ a=>exact castNegCF a

theorem castMulIntCF {R:Type u}[Ring R](a b:Int): ((Int.mul a b):R)=(a:R)*(b:R) := by
  cases a with
  | ofNat a=>
    cases b with
    | ofNat b=>change ((Int.ofNat (a*b)):R)=((Int.ofNat a):R)*((Int.ofNat b):R);rw [castPosCF,castPosCF,castPosCF,castMulCF]
    | negSucc b=>change ((Int.negOfNat (a*(b+1))):R)=((Int.ofNat a):R)*((Int.negSucc b):R);rw [castPosCF,castNegCF,castNegOfNatCF,castMulCF,mul_neg]
  | negSucc a=>
    cases b with
    | ofNat b=>change ((Int.negOfNat ((a+1)*b)):R)=((Int.negSucc a):R)*((Int.ofNat b):R);rw [castNegCF,castPosCF,castNegOfNatCF,castMulCF,neg_mul]
    | negSucc b=>change ((Int.ofNat ((a+1)*(b+1))):R)=((Int.negSucc a):R)*((Int.negSucc b):R);rw [castPosCF,castNegCF,castNegCF,castMulCF,neg_mul,mul_neg,neg_neg]
theorem intMulComm (a b : Int) : Int.mul a b=Int.mul b a := by
  cases a with
  | ofNat a =>
    cases b with
    | ofNat b => exact congrArg Int.ofNat (Nat.mul_comm a b)
    | negSucc b => exact congrArg Int.negOfNat (Nat.mul_comm a b.succ)
  | negSucc a =>
    cases b with
    | ofNat b => exact congrArg Int.negOfNat (Nat.mul_comm a.succ b)
    | negSucc b => exact congrArg Int.ofNat (Nat.mul_comm a.succ b.succ)

theorem negNegOfNat (n : Nat) : Int.neg (Int.negOfNat n) = Int.ofNat n := by
  cases n <;> rfl

theorem intMulNeg (a b : Int) : Int.mul a (Int.neg b)=Int.neg (Int.mul a b) := by
  cases a with
  | ofNat a =>
    cases b with
    | ofNat b =>
      cases b with
      | zero =>
        change Int.ofNat (a*0)=Int.neg (Int.ofNat (a*0))
        rw [Nat.mul_zero]; rfl
      | succ b => rfl
    | negSucc b => exact (negNegOfNat (a*b.succ)).symm
  | negSucc a =>
    cases b with
    | ofNat b =>
      cases b with
      | zero =>
        change Int.negOfNat (a.succ*0)=Int.neg (Int.negOfNat (a.succ*0))
        rw [Nat.mul_zero]; rfl
      | succ b => exact (negNegOfNat (a.succ*b.succ)).symm
    | negSucc b => rfl

theorem intNegMul (a b : Int) : Int.mul (Int.neg a) b=Int.neg (Int.mul a b) :=
  (intMulComm _ _).trans ((intMulNeg b a).trans (congrArg Int.neg (intMulComm b a)))

theorem intMulOne (a : Int) : Int.mul a 1 = a := by
  cases a with
  | ofNat a => exact congrArg Int.ofNat (Nat.mul_one a)
  | negSucc a => exact congrArg Int.negOfNat (Nat.mul_one a.succ)

theorem intAssocPos (a b c : Nat) :
    Int.mul (Int.mul (Int.ofNat a) (Int.ofNat b)) (Int.ofNat c) =
    Int.mul (Int.ofNat a) (Int.mul (Int.ofNat b) (Int.ofNat c)) :=
  congrArg Int.ofNat (natMulAssocCF a b c)

theorem assocNegLeft {a b c : Int}
    (h : Int.mul (Int.mul a b) c=Int.mul a (Int.mul b c)) :
    Int.mul (Int.mul (Int.neg a) b) c=Int.mul (Int.neg a) (Int.mul b c) :=
  (congrArg (fun z => Int.mul z c) (intNegMul a b)).trans
    ((intNegMul (Int.mul a b) c).trans ((congrArg Int.neg h).trans (intNegMul a (Int.mul b c)).symm))

theorem assocNegMid {a b c : Int}
    (h : Int.mul (Int.mul a b) c=Int.mul a (Int.mul b c)) :
    Int.mul (Int.mul a (Int.neg b)) c=Int.mul a (Int.mul (Int.neg b) c) :=
  (congrArg (fun z => Int.mul z c) (intMulNeg a b)).trans
    ((intNegMul (Int.mul a b) c).trans
      ((congrArg Int.neg h).trans
        ((intMulNeg a (Int.mul b c)).symm.trans
          (congrArg (Int.mul a) (intNegMul b c).symm))))

theorem assocNegRight {a b c : Int}
    (h : Int.mul (Int.mul a b) c=Int.mul a (Int.mul b c)) :
    Int.mul (Int.mul a b) (Int.neg c)=Int.mul a (Int.mul b (Int.neg c)) :=
  (intMulNeg (Int.mul a b) c).trans
    ((congrArg Int.neg h).trans
      ((intMulNeg a (Int.mul b c)).symm.trans
        (congrArg (Int.mul a) (intMulNeg b c).symm)))

theorem intMulAssoc (a b c : Int) : Int.mul (Int.mul a b) c=Int.mul a (Int.mul b c) := by
  cases a with
  | ofNat a =>
    cases b with
    | ofNat b =>
      cases c with
      | ofNat c => exact intAssocPos a b c
      | negSucc c => exact assocNegRight (intAssocPos a b c.succ)
    | negSucc b =>
      cases c with
      | ofNat c => exact assocNegMid (intAssocPos a b.succ c)
      | negSucc c => exact assocNegRight (assocNegMid (intAssocPos a b.succ c.succ))
  | negSucc a =>
    cases b with
    | ofNat b =>
      cases c with
      | ofNat c => exact assocNegLeft (intAssocPos a.succ b c)
      | negSucc c => exact assocNegRight (assocNegLeft (intAssocPos a.succ b c.succ))
    | negSucc b =>
      cases c with
      | ofNat c => exact assocNegMid (assocNegLeft (intAssocPos a.succ b.succ c))
      | negSucc c => exact assocNegRight (assocNegMid (assocNegLeft (intAssocPos a.succ b.succ c.succ)))



theorem intZeroAddCF (a:Int):Int.add (Int.ofNat 0) a=a := (intAddCommCF _ _).trans (intAddZeroCF a)
theorem intOneMulCF (a:Int):Int.mul (Int.ofNat 1) a=a := (intMulComm _ _).trans (intMulOne a)
theorem exact_cast_list_sum {R:Type u}[AddGroupWithOne R](s:List Int): ((s.foldr Int.add (Int.ofNat 0):Int):R)=(s.map (fun n:Int=>(n:R))).foldr (·+·) 0 :=
  listCastFold Int.add (·+·) (Int.ofNat 0) 0 (fun n:Int=>(n:R)) intZeroAddCF intAddZeroCF intAddAssocCF zero_add add_zero add_assoc castZeroCF castAddIntCF s

theorem exact_cast_list_prod {R:Type u}[Ring R](s:List Int): ((s.foldr Int.mul (Int.ofNat 1):Int):R)=(s.map (fun n:Int=>(n:R))).foldr (·*·) 1 :=
  listCastFold Int.mul (·*·) (Int.ofNat 1) 1 (fun n:Int=>(n:R)) intOneMulCF intMulOne intMulAssoc one_mul mul_one mul_assoc castOneCF castMulIntCF s
end Peanlib.CastIntListFold
#print axioms Peanlib.CastIntListFold.castDiffCF
#print axioms Peanlib.CastIntListFold.castAddIntCF
#print axioms Peanlib.CastIntListFold.castMulIntCF
#print axioms Peanlib.CastIntListFold.intMulAssoc
#print axioms Peanlib.CastIntListFold.exact_cast_list_sum
#print axioms Peanlib.CastIntListFold.exact_cast_list_prod
#print axioms Peanlib.CastIntListFold.castPosCF
#print axioms Peanlib.CastIntListFold.castNegCF
#print axioms Peanlib.CastIntListFold.castZeroCF
#print axioms Peanlib.CastIntListFold.castOneCF
#print axioms Peanlib.CastIntListFold.subZeroCF
#print axioms Peanlib.CastIntListFold.addNegSolveCF
#print axioms Peanlib.CastIntListFold.negLeftSolveCF
#print axioms Peanlib.CastIntListFold.natCastCommCF
#print axioms Peanlib.CastIntListFold.natCastCommNegCF
#print axioms Peanlib.CastIntListFold.castNegOfNatCF
#print axioms Peanlib.CastIntListFold.intZeroAddCF
#print axioms Peanlib.CastIntListFold.intOneMulCF

#print axioms Peanlib.CastIntListFold.addNegCancelCF
#print axioms Peanlib.CastIntListFold.cancelRightCF
#print axioms Peanlib.CastIntListFold.negZeroCF
