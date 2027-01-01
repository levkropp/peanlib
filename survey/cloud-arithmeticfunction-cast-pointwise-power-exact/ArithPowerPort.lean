import IntCastArithmeticPort
import Mathlib.NumberTheory.ArithmeticFunction.Zeta
namespace Peanlib.CloudArithPower
open Peanlib.CloudNatCastMapPrime Peanlib.CloudIntCastArithmetic
universe u
abbrev AF (R:Type u) [Zero R] := @ZeroHom Nat R ⟨0⟩ inferInstance
private def zetaNat : @AF Nat ⟨0⟩ := ⟨fun n=>if n=0 then 0 else 1,rfl⟩
private def zetaR (R:Type u) [AddMonoidWithOne R] : AF R :=
  ⟨fun n => (Nat.cast (zetaNat.toFun n):R),Nat.cast_zero⟩
private theorem zeroPowerPos {R:Type u} [MonoidWithZero R] {k:Nat} (hk:k≠0) : (0:R)^k=0 := by
  cases k with
  | zero=>exact False.elim (hk rfl)
  | succ n=>rw [pow_succ,mul_zero]
private def ppowCF {R:Type u} [Semiring R] (f:AF R) (k:Nat) : AF R :=
  if h:k=0 then zetaR R else ⟨fun n=>f.toFun n^k,by rw [f.map_zero'];exact zeroPowerPos h⟩
private def multCF {R:Type u} [MonoidWithZero R] (f:AF R) : Prop :=
  f.toFun 1=1 ∧ ∀ {m n:Nat}, Nat.gcd m n=1→f.toFun (m*n)=f.toFun m*f.toFun n
private theorem zetaApplyNonzero {R:Type u} [Semiring R] {n:Nat} (h:n≠0) : (zetaR R).toFun n=1 := by
  change (Nat.cast (if n=0 then 0 else 1):R)=1
  rw [if_neg h,Nat.cast_one]
private theorem mulNZ {m n:Nat} (hm:m≠0) (hn:n≠0) : m*n≠0 := by
  cases m with
  | zero=>exact False.elim (hm rfl)
  | succ m=>cases n with
    | zero=>exact False.elim (hn rfl)
    | succ n=>intro e;rw [Nat.mul_succ] at e;exact Nat.noConfusion e
private theorem zetaMult {R:Type u} [Semiring R] : multCF (zetaR R) := by
  refine ⟨zetaApplyNonzero (by decide),?_⟩
  intro m n _
  by_cases hm:m=0
  · subst m
    change (zetaR R).toFun (0*n)=(zetaR R).toFun 0*(zetaR R).toFun n
    rw [Nat.zero_mul,(zetaR R).map_zero',zero_mul]
  by_cases hn:n=0
  · subst n
    rw [Nat.mul_zero,(zetaR R).map_zero',mul_zero]
  rw [zetaApplyNonzero (mulNZ hm hn),zetaApplyNonzero hm,zetaApplyNonzero hn,one_mul]
private theorem powerOne {R:Type u} [Monoid R] (k:Nat) : (1:R)^k=1 :=
  propagate (fun k=>(1:R)^k=1) (pow_zero _) (fun k ih=>by rw [pow_succ,ih,mul_one]) k
private theorem powerMul {R:Type u} [CommMonoid R] (a b:R) (k:Nat) : (a*b)^k=a^k*b^k := by
  refine propagate (fun k=>(a*b)^k=a^k*b^k) ?_ ?_ k
  · rw [pow_zero,pow_zero,pow_zero,one_mul]
  · intro n ih
    rw [pow_succ,ih,pow_succ,pow_succ]
    calc
      (a^n*b^n)*(a*b)=a^n*(b^n*a)*b := by rw [mul_assoc,←mul_assoc (b^n),←mul_assoc]
      _ = a^n*a*(b^n*b) := by rw [mul_comm (b^n) a,mul_assoc,mul_assoc,mul_assoc]
theorem exactPointwisePower {R:Type u} [CommSemiring R] {f:AF R} (hf:multCF f) {k:Nat} :
    multCF (ppowCF f k) := by
  unfold ppowCF
  by_cases hk:k=0
  · rw [dif_pos hk];exact zetaMult
  · rw [dif_neg hk]
    constructor
    · change f.toFun 1^k=1
      rw [hf.1,powerOne]
    · intro m n hc
      change f.toFun (m*n)^k=f.toFun m^k*f.toFun n^k
      rw [hf.2 hc,powerMul]
#print axioms AF
#print axioms zetaNat
#print axioms zetaR
#print axioms zeroPowerPos
#print axioms ppowCF
#print axioms multCF
#print axioms zetaApplyNonzero
#print axioms zetaMult
#print axioms powerOne
#print axioms powerMul

private def multNatCF (f:@AF Nat ⟨0⟩) : Prop :=
  f.toFun 1=1 ∧ ∀ {m n:Nat}, Nat.gcd m n=1→f.toFun (m*n)=Nat.mul (f.toFun m) (f.toFun n)
private def multIntCF (f:@AF Int ⟨0⟩) : Prop :=
  f.toFun 1=1 ∧ ∀ {m n:Nat}, Nat.gcd m n=1→f.toFun (m*n)=Int.mul (f.toFun m) (f.toFun n)
private def castNatF {R:Type u} [AddMonoidWithOne R] (f:@AF Nat ⟨0⟩) : AF R :=
  ⟨fun n=>Nat.cast (f.toFun n),by rw [f.map_zero',Nat.cast_zero]⟩
local instance (priority:=4000) castIntZero {R:Type u} [g:AddGroupWithOne R] : Zero R := g.toAddMonoidWithOne.toAddMonoid.toAddZeroClass.toZero
private def castIntF {R:Type u} [AddGroupWithOne R] (f:@AF Int ⟨0⟩) : AF R :=
  ⟨fun n=>Int.cast (f.toFun n),(congrArg (fun z:Int=>(Int.cast z:R)) f.map_zero').trans ((ofNatCF 0).trans Nat.cast_zero)⟩
private theorem natMulCast {R:Type u} [Semiring R] (m n:Nat) : ((m*n:Nat):R)=(m:R)*n := by
  refine propagate (fun k=>((m*k:Nat):R)=(m:R)*k) ?_ ?_ n
  · rw [Nat.mul_zero,Nat.cast_zero,mul_zero]
  · intro k ih;rw [Nat.mul_succ,nAdd,ih,Nat.cast_succ,mul_add,mul_one]
theorem exactNatCast {R:Type u} {f:@AF Nat ⟨0⟩} [Semiring R] (h:multNatCF f) : multCF (castNatF (R:=R) f) := by
  constructor
  · change (Nat.cast (f.toFun 1):R)=1
    rw [h.1,Nat.cast_one]
  · intro m n hc
    change (Nat.cast (f.toFun (m*n)):R)=(Nat.cast (f.toFun m):R)*Nat.cast (f.toFun n)
    rw [h.2 hc]
    exact natMulCast _ _
theorem exactIntCast {R:Type u} {f:@AF Int ⟨0⟩} [Ring R] (h:multIntCF f) : multCF (castIntF (R:=R) f) := by
  constructor
  · change (Int.cast (f.toFun 1):R)=1
    rw [h.1]
    exact (ofNatCF 1).trans Nat.cast_one
  · intro m n hc
    change (Int.cast (f.toFun (m*n)):R)=(Int.cast (f.toFun m):R)*Int.cast (f.toFun n)
    rw [h.2 hc]
    exact iMul _ _
#print axioms multNatCF
#print axioms multIntCF
#print axioms castNatF
#print axioms castIntF
#print axioms natMulCast
end Peanlib.CloudArithPower
#print axioms Peanlib.CloudArithPower.exactNatCast
#print axioms Peanlib.CloudArithPower.exactIntCast
#print axioms Peanlib.CloudArithPower.exactPointwisePower
