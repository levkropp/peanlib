import WordPort
import Mathlib.Algebra.GroupWithZero.Divisibility
import Mathlib.Algebra.Divisibility.Units
namespace Peanlib.CloudDvdPower
open Peanlib.CloudNatCastMapPrime
universe u
variable {A:Type u}
section Monoid
variable [Monoid A] {a b:A} {m n:Nat}
private theorem powAdd (a:A) (m n:Nat) : a^(m+n)=a^m*a^n := by
  refine propagate (fun n=>a^(m+n)=a^m*a^n) ?_ ?_ n
  · rw [Nat.add_zero,pow_zero,mul_one]
  · intro k ih;rw [Nat.add_succ,pow_succ,pow_succ,ih,mul_assoc]
theorem powerDvd (a:A) (h:m≤n): a^m∣a^n := by
  obtain ⟨k,hk⟩:=Nat.le.dest h
  exact ⟨a^k,by rw [←powAdd,hk]⟩
theorem dvdPower (h:a∣b) : ∀ {n:Nat},n≠0→a∣b^n := by
  intro n hn
  cases n with
  | zero=>exact False.elim (hn rfl)
  | succ k=>
    obtain ⟨c,hc⟩:=h
    refine ⟨c*b^k,?_⟩
    have e:b^(k+1)=b*b^k:=by rw [Nat.add_comm,powAdd,pow_one]
    rw [e,←mul_assoc,←hc]
theorem dvdSelfPower (a:A) {n:Nat} (hn:n≠0) : a∣a^n :=
  dvdPower (show a∣a from ⟨1,(mul_one a).symm⟩) hn
end Monoid
section Comm
variable [CommMonoid A] {a b:A}
private theorem powMul (a b:A) (n:Nat) : (a*b)^n=a^n*b^n := by
  refine propagate (fun n=>(a*b)^n=a^n*b^n) ?_ ?_ n
  · rw [pow_zero,pow_zero,pow_zero,mul_one]
  · intro k ih;rw [pow_succ,pow_succ,pow_succ,ih]
    rw [mul_assoc, mul_assoc,←mul_assoc (b^k),mul_comm (b^k) a,mul_assoc a,←mul_assoc (a^k)]
theorem dvdBoth (h:a∣b) (n:Nat):a^n∣b^n := by
  obtain ⟨c,hc⟩:=h
  refine ⟨c^n,?_⟩
  rw [hc,powMul]
theorem dvdBothMono {m n:Nat} (h:a∣b) (hm:m≤n):a^m∣b^n := by
  obtain ⟨c,hc⟩:=dvdBoth h n
  obtain ⟨d,hd⟩:=powerDvd a hm
  exact ⟨d*c,by rw [hc,hd,mul_assoc]⟩
private theorem unitIff {x:A}: IsUnit x ↔ x∣1 := by
  constructor
  · intro h;obtain ⟨u,rfl⟩:=h; exact ⟨(↑u⁻¹:A),u.mul_inv.symm⟩
  · intro h;obtain ⟨y,hy⟩:=h
    exact ⟨⟨x,y,hy.symm,(mul_comm y x).trans hy.symm⟩,rfl⟩
theorem selfIff {x:A} {n:Nat}:x∣x^n ↔ n≠0 ∨ IsUnit x := by
  cases n with
  | zero =>
    rw [pow_zero]
    constructor
    · intro h;exact Or.inr (unitIff.mpr h)
    · intro h;cases h with
      | inl h=>exact False.elim (h rfl)
      | inr h=>exact unitIff.mp h
  | succ k=>exact ⟨fun _=>Or.inl (Nat.noConfusion ·),fun _=>dvdSelfPower x (Nat.noConfusion ·)⟩
end Comm

section Cancel
variable [s:CommMonoidWithZero A] [c:IsCancelMulZero A] {a:A} {m n:Nat}
local instance (priority:=4000) cleanCM : CommMonoid A := s.toCommMonoid
local instance (priority:=4000) cleanM : Monoid A := s.toCommMonoid.toMonoid
private theorem powerNZ (a:A) (h:a≠0) (n:Nat):a^n≠0 := by
  refine propagate (fun n=>a^n≠0) ?_ ?_ n
  · rw [pow_zero]
    intro e
    apply h
    calc a=a*1:=(mul_one a).symm
      _=a*0:=congrArg (fun z:A=>a*z) e
      _=0:=mul_zero a
  · intro k ih;rw [pow_succ]
    intro e
    apply h
    have he : a^k*a=a^k*0 := e.trans (mul_zero _).symm
    exact c.toIsLeftCancelMulZero.mul_left_cancel_of_ne_zero ih he
theorem powerIff (ha0:a≠0) (ha:¬IsUnit a) : a^n∣a^m ↔ n≤m := by
  constructor
  · intro h
    apply Nat.le_of_not_gt
    intro hl
    obtain ⟨d,hd⟩:=powerDvd a (show m+1≤n from hl)
    obtain ⟨e,he⟩:=h
    have hEq:a^m*1=a^m*(a*(d*e)) := by
      rw [mul_one,←mul_assoc,←mul_assoc,←pow_succ,←hd,←he]
    have h1:1=a*(d*e):=c.toIsLeftCancelMulZero.mul_left_cancel_of_ne_zero (powerNZ a ha0 m) hEq
    exact ha (unitIff.mpr ⟨d*e,h1⟩)
  · exact powerDvd a
end Cancel
end Peanlib.CloudDvdPower
