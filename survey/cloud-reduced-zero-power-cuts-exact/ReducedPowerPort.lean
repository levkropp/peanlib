import NilpotentPowerPort
namespace Peanlib.CloudReducedPower
open Peanlib.CloudNilpotentPower Peanlib.CloudNatCastMapPrime
universe u
section
variable {M:Type u} [MonoidWithZero M] {a:M} {n:Nat}
theorem zeroPowCond (n:Nat) : (0:M)^n=if n=0 then 1 else 0 := by
  cases n with
  | zero=>exact pow_zero 0
  | succ k=>exact zeroPower (fun h=>Nat.noConfusion h)
private theorem oneNZ [Nontrivial M] : (1:M)≠0 := by
  intro h
  obtain ⟨x,y,hxy⟩:=exists_pair_ne M
  have e (a:M):a=0:=by
    calc a=a*1:=(mul_one a).symm
      _=a*0:=congrArg (fun b:M=>a*b) h
      _=0:=mul_zero a
  exact hxy ((e x).trans (e y).symm)
theorem zeroPowOne [Nontrivial M] : (0:M)^n=1↔n=0 := by
  constructor
  · intro h;cases n with
    | zero=>rfl
    | succ k=>exact False.elim (oneNZ ((zeroPower (fun e=>Nat.noConfusion e)).symm.trans h |>.symm))
  · intro h;subst n;exact pow_zero 0
section
variable [IsReduced M]
theorem reducedPowerIff (hn:n≠0) : a^n=0↔a=0 := powEqZero hn
theorem reducedPowerNZIff (hn:n≠0) : a^n≠0↔a≠0 := powNeZero hn
theorem reducedPowerNZ (n:Nat) (ha:a≠0) : a^n≠0 := by
  cases n with
  | zero=>intro h;exact ha (IsReduced.eq_zero a ⟨0,h⟩)
  | succ k=>exact (powNeZero (fun e=>Nat.noConfusion e)).mpr ha
theorem reducedPowerBoth [Nontrivial M] : a^n=0↔a=0∧n≠0 := powEqZeroBoth
end
theorem neZeroPower [IsReduced M] [NeZero a] : NeZero (a^n) :=
  ⟨reducedPowerNZ n NeZero.out⟩
end
end Peanlib.CloudReducedPower
