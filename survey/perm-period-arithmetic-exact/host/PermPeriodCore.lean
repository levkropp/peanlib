-- Source-only: periodic finite exponent reduction for arbitrary supplied permutation.
import CycleDomainCore
import RemainderSupport
open Peanlib.SameCycleCore Peanlib.CycleDomainCore
open Peanlib.FormPermModuloSupport Peanlib.FormPermRemainder
open Peanlib.SameCycleExponentLink
namespace Peanlib.PermPeriodCore
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 100000
variable {A:Type u}

-- The finite step is reduced through the checked PA arbitrary modulus-multiple
-- formula and residue successor. The hypothesis is a pointwise period, not a
-- global finite carrier or an assertion of equality of arbitrary functions.
theorem iterModPeriodCF (f:A→A)(x:A)(m:Nat)(hm:0<m)
    (period:Nat.iterate f m x=x)(n:Nat):
    Nat.iterate f n x=Nat.iterate f (n%m) x := by
  induction n with
  | zero =>
    rw [fmZeroPA ReplayModulo.exportedNegative m]
  | succ n ih =>
    have hr: n%m<m:=Nat.mod_lt n hm
    have hle:n%m+1≤m:=hr
    have step:(n+1)%m=(n%m+1)%m:=(modSuccPA hm n).symm
    rw [iterEndStep f n x,ih,step]
    by_cases he:n%m+1=m
    · rw [he,fmSelfPA ReplayModulo.exportedNegative hm]
      exact (iterEndStep f (n%m) x).symm.trans ((congrArg (fun j=>Nat.iterate f j x) he).trans period)
    · have hs:n%m+1<m:=Nat.lt_of_le_of_ne hle he
      rw [fmSmallPA ReplayModulo.exportedNegative hs,iterEndStep f (n%m) x]

theorem inversePeriodCF (p:Equiv.Perm A)(x:A)(m:Nat)(h:Nat.iterate p.toFun m x=x):
    Nat.iterate p.invFun m x=x :=
  (congrArg (Nat.iterate p.invFun m) h).symm.trans (iterLeft p m x)

theorem periodOneCF (f:A→A){x:A}(h:f x=x)(n:Nat):Nat.iterate f n x=x := by
  have e:=iterModPeriodCF f x 1 (Nat.zero_lt_succ 0) h n
  have hz:n%1=0:=Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.mod_lt n (Nat.zero_lt_succ 0)))
  exact e.trans (congrArg (fun j=>Nat.iterate f j x) hz)

theorem periodTwoCF (f:A→A){x:A}(h:f (f x)=x)(n:Nat):
    Nat.iterate f n x=x∨Nat.iterate f n x=f x := by
  have e:=iterModPeriodCF f x 2 (Nat.zero_lt_succ 1) h n
  have hr:n%2<2:=Nat.mod_lt _ (Nat.zero_lt_succ 1)
  cases he:n%2 with
  | zero=>exact Or.inl (e.trans (congrArg (fun j=>Nat.iterate f j x) he))
  | succ k=>
    have hk:k=0:=Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ (by change k+1<2; exact Eq.mp (congrArg (fun t:Nat=>t<2) he) hr)))
    have hz:n%2=1:=he.trans (congrArg Nat.succ hk)
    exact Or.inr (e.trans (congrArg (fun j=>Nat.iterate f j x) hz))

theorem signedPeriodOneCF (p:Equiv.Perm A){x:A}(h:p.toFun x=x)(n:Int):
    (zpowCF p n).toFun x=x := by
  cases n with
  | ofNat n=>exact periodOneCF p.toFun h n
  | negSucc n=>exact periodOneCF p.invFun (fixedInvCF p h) (n+1)

theorem signedPeriodTwoCF (p:Equiv.Perm A){x:A}(h:p.toFun (p.toFun x)=x)(n:Int):
    (zpowCF p n).toFun x=x∨(zpowCF p n).toFun x=p.toFun x := by
  cases n with
  | ofNat n=>exact periodTwoCF p.toFun h n
  | negSucc n=>
    have hi:Nat.iterate p.invFun 2 x=x:=inversePeriodCF p x 2 h
    have hf:p.invFun x=p.toFun x:=(congrArg p.invFun h).symm.trans (p.left_inv (p.toFun x))
    exact (periodTwoCF p.invFun hi (n+1)).imp id (fun e=>e.trans hf)

-- Direct PA additive commutation actually shifts iteration from left to right.
theorem commuteStepPA (f:A→A)(n:Nat)(x:A):
    f (Nat.iterate f n x)=Nat.iterate f n (f x) :=
  (iterAdd f 1 n x).symm.trans
    ((congrArg (fun j=>Nat.iterate f j x) (expCommPA 1 n)).trans (iterAdd f n 1 x))

theorem commuteInverseStepPA (p:Equiv.Perm A)(n:Nat)(x:A):
    p.toFun (Nat.iterate p.invFun n x)=Nat.iterate p.invFun n (p.toFun x) := by
  apply equivInjCF (invCF p)
  change p.invFun (p.toFun (Nat.iterate p.invFun n x))=p.invFun (Nat.iterate p.invFun n (p.toFun x))
  rw [p.left_inv,commuteStepPA p.invFun n,p.left_inv]

theorem signedCommuteStepPA (p:Equiv.Perm A)(n:Int)(x:A):
    p.toFun ((zpowCF p n).toFun x)=(zpowCF p n).toFun (p.toFun x) := by
  cases n with
  | ofNat n=>exact commuteStepPA p.toFun n x
  | negSucc n=>exact commuteInverseStepPA p (n+1) x

end Peanlib.PermPeriodCore
