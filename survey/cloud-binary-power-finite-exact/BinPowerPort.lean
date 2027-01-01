import Replay
import NatBinaryRecExact
import Mathlib.Algebra.Group.Defs
namespace Peanlib.CloudBinaryPower
open Peanlib.NatBinaryRecExact
universe u
set_option maxHeartbeats 0
variable {M:Type u} [Semigroup M] [One M]
private theorem posSucc {k:Nat} (hk:k≠0) (a:M) :
    npowRec' (k+1) a=npowRec' k a*a := by
  cases k with
  | zero=>exact False.elim (hk rfl)
  | succ k=>rfl
private theorem doubleNZ {k:Nat} (hk:k≠0) : 2*k≠0 := by
  cases k with
  | zero=>exact False.elim (hk rfl)
  | succ k=>intro e;rw [Nat.mul_succ] at e;exact Nat.noConfusion e
private theorem twoMulRec (k:Nat) (a:M) : npowRec' (2*k) a=npowRec' k (a*a) := by
  induction k with
  | zero=>rfl
  | succ k ih=>
    cases k with
    | zero=>rfl
    | succ k=>
      rw [Nat.mul_succ]
      change npowRec' (2*k.succ+1+1) a=npowRec' (k.succ+1) (a*a)
      rw [posSucc (fun h=>Nat.noConfusion h),posSucc (doubleNZ (fun h=>Nat.noConfusion h)),posSucc (fun h=>Nat.noConfusion h),ih]
      exact mul_assoc _ _ _
private theorem mulCommRec (k:Nat) (hk:k≠0) (a:M) : a*npowRec' k a=npowRec' k a*a := by
  induction k with
  | zero=>exact False.elim (hk rfl)
  | succ k ih=>
    cases k with
    | zero=>rfl
    | succ k=>rw [posSucc (fun h=>Nat.noConfusion h),←mul_assoc,ih (fun h=>Nat.noConfusion h)]
private theorem simpleRec (k:Nat) (a:M) : npowRec (k+1) a=1*npowRec' (k+1) a := by
  induction k with
  | zero=>rfl
  | succ k ih=>
    change npowRec (k+1) a*a=1*(npowRec' (k+1) a*a)
    rw [ih,mul_assoc]
private def goBase : M→M→M := fun y _=>y
private def goStep (b:Bool) (_:Nat) (fn:M→M→M) : M→M→M := fun y x=>fn (cond b (y*x) y) (x*x)
private def goCF (k:Nat) : M→M→M := binaryRecCF (goBase (M:=M)) (goStep (M:=M)) k
private theorem goZero (a b:M) : goCF 0 a b=a := by
  unfold goCF
  exact congrArg (fun f:M→M→M=>f a b) (recZero (goBase (M:=M)) (goStep (M:=M)))
private theorem goOne (a b:M) : goCF 1 a b=a*b := by
  unfold goCF
  exact congrArg (fun f:M→M→M=>f a b) (recOne Replay.exportedNegative (goBase (M:=M)) (goStep (M:=M)))
private theorem goBit (b:Bool) (k:Nat) (hk:k≠0) (a x:M) :
    goCF (Nat.bit b k) a x=goCF k (cond b (a*x) a) (x*x) := by
  unfold goCF
  exact congrArg (fun f:M→M→M=>f a x) (recEq Replay.exportedNegative (goBase (M:=M)) (goStep (M:=M)) b k (Or.inr (fun e=>False.elim (hk e))))
private theorem positiveGo (k:Nat) : k≠0→∀ a x:M,goCF k a x=a*npowRec' k x := by
  refine binaryRecOneCF (motive:=fun k=>k≠0→∀ a x:M,goCF k a x=a*npowRec' k x) ?_ ?_ ?_ k
  · intro h;exact False.elim (h rfl)
  · intro _ a x;exact goOne a x
  · intro b k hk ih _ a x
    rw [goBit b k hk,ih hk]
    cases b with
    | false=>
      change a*npowRec' k (x*x)=a*npowRec' (2*k) x
      rw [twoMulRec]
    | true=>
      change (a*x)*npowRec' k (x*x)=a*npowRec' (2*k+1) x
      rw [←twoMulRec, mul_assoc,mulCommRec (2*k) (doubleNZ hk),posSucc (doubleNZ hk)]
theorem exactGo (k:Nat) (m n:M) : goCF (k+1) m n=m*npowRec' (k+1) n :=
  positiveGo k.succ (fun h=>Nat.noConfusion h) m n
private def powCF (k:Nat) (m:M) : M := goCF k 1 m
theorem exactSucc (n:Nat) (m:M) : powCF (n+1) m=powCF n m*m := by
  cases n with
  | zero=>unfold powCF;rw [goOne,goZero]
  | succ k=>unfold powCF;rw [exactGo,exactGo,posSucc (fun h=>Nat.noConfusion h),mul_assoc]
#print axioms exactGo
#print axioms exactSucc

section Additive
variable {A:Type u} [AddSemigroup A] [Zero A]
local instance (priority:=4000) tagSemigroup : Semigroup (Multiplicative A) where
  mul := fun a b => (show A from a)+(show A from b)
  mul_assoc := fun a b c => add_assoc (show A from a) (show A from b) (show A from c)
local instance (priority:=4000) tagOne : One (Multiplicative A) := ⟨(0:A)⟩
private def addGoCF (k:Nat) (a x:A) : A := @goCF (Multiplicative A) tagSemigroup k a x
private def addBinCF (k:Nat) (a:A) : A := @powCF (Multiplicative A) tagSemigroup tagOne k a
private def tagRec (k:Nat) (a:A) : A := @npowRec' (Multiplicative A) tagOne tagSemigroup.toMul k a
private theorem tagRecEq (k:Nat) (a:A) : tagRec k a=nsmulRec' k a := by
  induction k with
  | zero=>rfl
  | succ k ih=>cases k with
    | zero=>rfl
    | succ k=>change tagRec k.succ a+a=nsmulRec' k.succ a+a;rw [ih]
theorem exactAddGo (k:Nat) (m n:A) : addGoCF (k+1) m n=m+nsmulRec' (k+1) n :=
  (show addGoCF (k+1) m n=m+tagRec (k+1) n from @exactGo (Multiplicative A) tagSemigroup tagOne k m n).trans
    (congrArg (fun t:A=>m+t) (tagRecEq (k+1) n))
theorem exactAddSucc (n:Nat) (m:A) : addBinCF (n+1) m=addBinCF n m+m :=
  @exactSucc (Multiplicative A) tagSemigroup tagOne n m
end Additive
#print axioms exactAddGo
#print axioms exactAddSucc
end Peanlib.CloudBinaryPower
