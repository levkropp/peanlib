import GroupPowerPort
import Mathlib.Algebra.GroupWithZero.Basic
namespace Peanlib.CloudNilpotentPower
open Peanlib.CloudGroupPower Peanlib.CloudNatCastMapPrime
universe u
set_option linter.unusedSectionVars false
section Nilpotent
theorem nilSucc (n:Nat) {S:Type u} [MonoidWithZero S] {x:S} (hx:IsNilpotent x) : IsNilpotent (x^n.succ) := by
  obtain ⟨N,hN⟩:=hx
  refine ⟨N,?_⟩
  rw [←mulPower,Nat.succ_mul,addPower,hN,mul_zero]
theorem nilOfPow {R:Type u} [MonoidWithZero R] {x:R} {m:Nat} (h:IsNilpotent (x^m)) : IsNilpotent x := by
  obtain ⟨n,hn⟩:=h
  exact ⟨m*n,(mulPower x m n).trans hn⟩
theorem nilPositive {n:Nat} {S:Type u} [MonoidWithZero S] {x:S} (hx:IsNilpotent x) (hn:n≠0) : IsNilpotent (x^n) := by
  cases n with
  | zero=>exact False.elim (hn rfl)
  | succ k=>exact nilSucc k hx
theorem nilIff {n:Nat} {S:Type u} [MonoidWithZero S] {x:S} (hn:n≠0) : IsNilpotent (x^n)↔IsNilpotent x :=
  ⟨nilOfPow,fun h=>nilPositive h hn⟩
end Nilpotent
section Zero
variable {M:Type u} [MonoidWithZero M] {a:M} {n:Nat}
theorem zeroOfLe {m n:Nat} (h:m≤n) (ha:a^m=0) : a^n=0 := by
  obtain ⟨k,hk⟩:=Nat.le.dest h
  exact hk ▸ ((addPower a m k).trans (by rw [ha,zero_mul]))
theorem zeroMulOfLe {a b:M} {m n:Nat} (h:m≤n) (ha:a^m*b=0) : a^n*b=0 := by
  obtain ⟨k,hk⟩:=Nat.le.dest h
  rw [←hk,Nat.add_comm,addPower,mul_assoc,ha,mul_zero]
theorem zeroPower : ∀ {n:Nat},n≠0→(0:M)^n=0 := by
  intro n hn
  exact zeroOfLe (Nat.pos_of_ne_zero hn) (pow_one 0)
private theorem oneNZ [Nontrivial M] : (1:M)≠0 := by
  intro h
  obtain ⟨x,y,hxy⟩:=exists_pair_ne M
  have e (a:M):a=0:=by
    calc a=a*1:=(mul_one a).symm
      _=a*0:=congrArg (fun b:M=>a*b) h
      _=0:=mul_zero a
  exact hxy ((e x).trans (e y).symm)
theorem baseNZ (hn:n≠0) (ha:a^n≠0) : a≠0 := by
  intro e;subst a;exact ha (zeroPower hn)
theorem zeroPowerZero [Nontrivial M] : (0:M)^n=0↔n≠0 := by
  constructor
  · intro h e;rw [e,pow_zero] at h;exact oneNZ h
  · exact zeroPower
section Reduced
variable [IsReduced M]
theorem powEqZero (hn:n≠0) : a^n=0↔a=0 :=
  ⟨fun h=>IsReduced.eq_zero a ⟨n,h⟩,fun h=>h.symm▸zeroPower hn⟩
theorem powNeZero (hn:n≠0) : a^n≠0↔a≠0 :=
  ⟨baseNZ hn,fun ha h=>ha ((powEqZero hn).mp h)⟩
theorem powEqZeroBoth [Nontrivial M] : a^n=0↔a=0∧n≠0 := by
  constructor
  · intro h
    have hn:n≠0:=by intro e;rw [e,pow_zero] at h;exact oneNZ h
    exact ⟨(powEqZero hn).mp h,hn⟩
  · intro ⟨ha,hn⟩;exact (powEqZero hn).mpr ha
end Reduced
end Zero
end Peanlib.CloudNilpotentPower
