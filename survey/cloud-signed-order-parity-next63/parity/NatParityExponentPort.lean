import SignedParityPort
namespace Peanlib.CloudNatParityExponent
open Peanlib.CloudGroupPower Peanlib.CloudIntCastArithmetic Peanlib.CloudNatCastMapPrime Peanlib.Compare
universe u
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false

section Semiring
variable {R : Type u} [Semiring R]
abbrev OddCF (a : R) := ∃ k : R, a = (Nat.cast 2:R)*k+1

private theorem oddOneCF : OddCF (1:R) := ⟨0, by rw [mul_zero,zero_add]⟩
private theorem oddMulCF {a b : R} (ha : OddCF a) (hb : OddCF b) : OddCF (a*b) := by
  obtain ⟨m,hm⟩ := ha
  obtain ⟨n,hn⟩ := hb
  refine ⟨m*b+n,?_⟩
  calc
    a*b = ((Nat.cast 2:R)*m+1)*b := congrArg (fun x=>x*b) hm
    _ = ((Nat.cast 2:R)*m)*b+b := by rw [add_mul,one_mul]
    _ = (Nat.cast 2:R)*(m*b)+b := by rw [mul_assoc]
    _ = (Nat.cast 2:R)*(m*b)+((Nat.cast 2:R)*n+1) := congrArg (fun x => (Nat.cast 2:R)*(m*b)+x) hn
    _ = (Nat.cast 2:R)*(m*b+n)+1 := by rw [mul_add,add_assoc]

variable {a b : R}

theorem evenPower (h : Even a) : ∀ {n : Nat}, n≠0 → Even (a^n) := by
  intro n hn
  cases n with
  | zero => exact False.elim (hn rfl)
  | succ n =>
    obtain ⟨k,hk⟩ := h
    refine ⟨k*a^n,?_⟩
    rw [leftSucc,hk,add_mul]

theorem oddPower {R : Type u} [Semiring R] {a : R} {n : Nat}
    (ha : ∃ k : R, a=(Nat.cast 2:R)*k+1) : ∃ k : R, a^n=(Nat.cast 2:R)*k+1 := by
  refine propagate (fun k=>OddCF (a^k)) ?_ ?_ n
  · rw [pow_zero]; exact oddOneCF
  · intro k ih
    rw [pow_succ]
    exact oddMulCF ih ha

private theorem nMulSemiring {R : Type u} [Semiring R] (m n : Nat) :
    ((m*n:Nat):R) = (m:R)*(n:R) := by
  refine propagate (fun k => ((m*k:Nat):R) = (m:R)*(k:R)) ?_ ?_ n
  · rw [Nat.mul_zero,Nat.cast_zero,mul_zero]
  · intro k ih
    rw [Nat.mul_succ,nAdd,ih,Nat.cast_succ,mul_add,mul_one]

theorem oddNatCast {R : Type u} [Semiring R] {n : Nat}
    (hn : ∃ k : Nat, n=2*k+1) : ∃ k : R, (n:R)=(Nat.cast 2:R)*k+1 := by
  obtain ⟨k,rfl⟩ := hn
  refine ⟨(k:R),?_⟩
  have hm : ((2*k:Nat):R) = (Nat.cast 2:R)*(k:R) := nMulSemiring 2 k
  calc
    ((2*k+1:Nat):R) = ((2*k:Nat):R)+((1:Nat):R) := nAdd (2*k) 1
    _ = (Nat.cast 2:R)*(k:R)+1 := congrArg₂ (fun x y:R=>x+y) hm Nat.cast_one

theorem oddPowSumZero {R : Type u} [Semiring R] {a b : R} {n : Nat} [IsCancelAdd R]
    (hn : ∃ k : Nat, n=2*k+1) (hab : a+b=0) : a^n+b^n=0 := by
  obtain ⟨k,rfl⟩ := hn
  have squareEq : a^2=b^2 := by
    apply add_right_cancel (b:=a*b)
    calc
      a^2+a*b = a*(a+b) := by rw [mul_add,pow_succ,pow_one]
      _ = 0 := by rw [hab,mul_zero]
      _ = (b+a)*b := by rw [add_comm b a,hab,zero_mul]
      _ = b^2+a*b := by rw [add_mul,pow_succ,pow_one]
  refine propagate (fun k => a^(2*k+1)+b^(2*k+1)=0) ?_ ?_ k
  · change a^1+b^1=0
    rw [pow_one,pow_one]; exact hab
  · intro k ih
    have e : 2*k.succ+1=(2*k+1)+2 := by rw [Nat.mul_succ,Nat.add_right_comm]
    rw [e,addPower a (2*k+1) 2,addPower b (2*k+1) 2,←squareEq,←add_mul,ih,zero_mul]
end Semiring
end Peanlib.CloudNatParityExponent
