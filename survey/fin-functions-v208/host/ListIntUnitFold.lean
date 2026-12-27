import ListAntiFold
open Peanlib.ListAntiFold Peanlib.FinTupleCons Peanlib.ScopeListSum Peanlib.MatrixDotFinite Peanlib.MatrixReflectionFinite
namespace Peanlib.ListIntUnitFold
set_option maxHeartbeats 0

-- Explicit primitive Nat associativity (the convenience theorem carries propext).
theorem natMulAssocCF (a b c:Nat):a*b*c=a*(b*c) := by
  induction c with
  | zero=>rw [Nat.mul_zero,Nat.mul_zero,Nat.mul_zero]
  | succ c ih=>rw [Nat.mul_succ (a*b) c,Nat.mul_succ b c,Nat.mul_add,ih]

-- Independently proved signed constructor arithmetic from the public v146 support.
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


theorem intOneMulCF (a:Int):Int.mul (Int.ofNat 1) a=a := (intMulComm _ _).trans (intMulOne a)

theorem natFactorsOneCF {a b:Nat}(h:a*b=1):a=1∧b=1 := by
  cases a with
  | zero=>rw [Nat.zero_mul] at h;exact False.elim (Nat.noConfusion h)
  | succ a=>
    cases b with
    | zero=>rw [Nat.mul_zero] at h;exact False.elim (Nat.noConfusion h)
    | succ b=>
      have hh:(a+1)*b+(a+1)=1:=(Nat.mul_succ (a+1) b).symm.trans h
      have hle:a+1≤1:=Eq.mp (congrArg (fun t:Nat=>a+1≤t) hh) (Nat.le_add_left (a+1) ((a+1)*b))
      have ea:a+1=1:=Nat.le_antisymm hle (Nat.succ_le_succ (Nat.zero_le a))
      have eb:b+1=1:=(Nat.one_mul _).symm.trans ((congrArg (·*(b+1)) ea).symm.trans h)
      exact ⟨ea,eb⟩

theorem negAbsCF (a:Nat):(Int.negOfNat a).natAbs=a := by cases a <;> rfl

theorem mulNegOneCasesCF {a b:Int}(h:Int.mul a b=Int.negSucc 0):
    (a=Int.ofNat 1∧b=Int.negSucc 0)∨(a=Int.negSucc 0∧b=Int.ofNat 1) := by
  cases a with
  | ofNat a=>
    cases b with
    | ofNat b=>change Int.ofNat (a*b)=Int.negSucc 0 at h;exact False.elim (nomatch h)
    | negSucc b=>
      change Int.negOfNat (a*(b+1))=Int.negSucc 0 at h
      have hm:a*(b+1)=1:=(negAbsCF _).symm.trans (congrArg Int.natAbs h)
      obtain ⟨ha,hb⟩:=natFactorsOneCF hm
      exact Or.inl ⟨congrArg Int.ofNat ha,congrArg Int.negSucc (Nat.succ.inj hb)⟩
  | negSucc a=>
    cases b with
    | ofNat b=>
      change Int.negOfNat ((a+1)*b)=Int.negSucc 0 at h
      have hm:(a+1)*b=1:=(negAbsCF _).symm.trans (congrArg Int.natAbs h)
      obtain ⟨ha,hb⟩:=natFactorsOneCF hm
      exact Or.inr ⟨congrArg Int.negSucc (Nat.succ.inj ha),congrArg Int.ofNat hb⟩
    | negSucc b=>change Int.ofNat ((a+1)*(b+1))=Int.negSucc 0 at h;exact False.elim (nomatch h)

theorem finiteNegOneMemberPA (n:Nat)(f:Fin n→Int)(h:(List.ofFn f).foldr Int.mul (Int.ofNat 1)=Int.negSucc 0):∃ i:Fin n,f i=Int.negSucc 0 := by
  induction n with
  | zero=>exact False.elim (nomatch h)
  | succ n ih=>
    rw [ofFnSnocPA C n f,foldSnocCF Int.mul (Int.ofNat 1) intOneMulCF intMulOne intMulAssoc] at h
    cases mulNegOneCasesCF h with
    | inl h=>exact ⟨Fin.last n,h.2⟩
    | inr h=>obtain ⟨i,hi⟩:=ih (fun i:Fin n=>f i.castSucc) h.1;exact ⟨i.castSucc,hi⟩

theorem exact_neg_one_mem_of_prod_eq_neg_one {l:List Int}(h:l.foldr Int.mul (Int.ofNat 1)=Int.negSucc 0):Int.negSucc 0∈l := by
  have e:=ofFnInversePA (shiftC C) (unshiftC C) (zeroC C) l
  have h':(List.ofFn l.get).foldr Int.mul (Int.ofNat 1)=Int.negSucc 0:=e.symm ▸ h
  obtain ⟨i,hi⟩:=finiteNegOneMemberPA l.length l.get h'
  exact hi ▸ basicGetMemPA (unshiftC C) l i
end Peanlib.ListIntUnitFold
#print axioms Peanlib.ListIntUnitFold.exact_neg_one_mem_of_prod_eq_neg_one
