import ListAntiFold
open Peanlib.ListAntiFold Peanlib.FinTupleCons Peanlib.ScopeListSum Peanlib.MatrixDotFinite Peanlib.MatrixReflectionFinite
namespace Peanlib.ListSignedPowerFold
universe u v
set_option maxHeartbeats 0

section SignedPower
variable {K:Type u}[DivisionCommMonoid K]
local instance (priority:=10000) cleanInvD : Inv K := (divisionInvCF (K:=K)).toInv
local instance (priority:=10000) cleanOneD : One K := (divisionInvCF (K:=K)).toMonoid.toMulOneClass.toOne
local instance (priority:=10000) cleanMulD : Mul K := (divisionInvCF (K:=K)).toMonoid.toMulOneClass.toMul
local instance (priority:=10000) cleanZPowD : ZPow K := (divisionInvCF (K:=K)).toZPow

theorem invOneCF : (1:K)⁻¹=1 := DivisionMonoid.inv_eq_of_mul 1 1 (mul_one 1)
theorem fourMulCF (a b c d:K):(a*b)*(c*d)=(a*c)*(b*d) := by
  rw [mul_assoc a b,←mul_assoc b c,mul_comm b c,mul_assoc c b,←mul_assoc a c]

theorem oneNatZpowCF (n:Nat):(1:K)^(Int.ofNat n)=1 := by
  induction n with
  | zero=>exact DivInvMonoid.zpow_zero' (1:K)
  | succ n ih=>exact (DivInvMonoid.zpow_succ' n (1:K)).trans ((congrArg (·*1) ih).trans (mul_one 1))

theorem oneSignedZpowCF (n:Int):(1:K)^n=1 := by
  cases n with
  | ofNat n=>exact oneNatZpowCF n
  | negSucc n=>exact (DivInvMonoid.zpow_neg' n (1:K)).trans ((congrArg (fun a:K=>a⁻¹) (oneNatZpowCF n.succ)).trans invOneCF)

theorem mulNatZpowCF (a b:K)(n:Nat):(a*b)^(Int.ofNat n)=a^(Int.ofNat n)*b^(Int.ofNat n) := by
  induction n with
  | zero=>
    exact (DivInvMonoid.zpow_zero' (a*b)).trans (((congrArg (fun x:K=>x*b^(Int.ofNat 0)) (DivInvMonoid.zpow_zero' a)).trans ((congrArg (fun y:K=>(1:K)*y) (DivInvMonoid.zpow_zero' b)).trans (mul_one 1))).symm)
  | succ n ih=>
    exact (DivInvMonoid.zpow_succ' n (a*b)).trans ((congrArg (·*(a*b)) ih).trans ((fourMulCF _ _ _ _).trans ((congrArg (fun x:K=>x*(b^(Int.ofNat n)*b)) (DivInvMonoid.zpow_succ' n a).symm).trans (congrArg (fun y:K=>a^(Int.ofNat n.succ)*y) (DivInvMonoid.zpow_succ' n b).symm))))

theorem mulSignedZpowCF (a b:K)(n:Int):(a*b)^n=a^n*b^n := by
  cases n with
  | ofNat n=>exact mulNatZpowCF a b n
  | negSucc n=>
    exact (DivInvMonoid.zpow_neg' n (a*b)).trans ((congrArg (fun x:K=>x⁻¹) (mulNatZpowCF a b n.succ)).trans ((DivisionMonoid.mul_inv_rev _ _).trans ((mul_comm _ _).trans ((congrArg (fun x:K=>x*(b^(Int.ofNat n.succ))⁻¹) (DivInvMonoid.zpow_neg' n a).symm).trans (congrArg (fun y:K=>a^(Int.negSucc n)*y) (DivInvMonoid.zpow_neg' n b).symm)))))

theorem exact_prod_zpow {r:Int}{l:List K}:l.prod^r=(l.map (fun x=>x^r)).prod :=
  mapFoldPA (·*·) (·*·) 1 1 (fun x=>x^r) one_mul mul_one mul_assoc one_mul mul_one mul_assoc (oneSignedZpowCF r) (fun a b=>mulSignedZpowCF a b r) l
end SignedPower
#print axioms exact_prod_zpow
end Peanlib.ListSignedPowerFold
