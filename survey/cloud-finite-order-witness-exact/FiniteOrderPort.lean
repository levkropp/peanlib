import CastMapPrimePort
import Mathlib.GroupTheory.OrderOfElement
namespace Peanlib.CloudFiniteOrder
open Peanlib.CloudNatCastMapPrime Function
set_option linter.translateGenerateName false
universe u v
variable {M:Type u} [Monoid M] {a x:M} {n:Nat}
@[to_additive iterSumDirect]
theorem iterPowDirect (x:M) (n:Nat) (y:M) : (x*·)^[n] y=x^n*y := by
  refine propagate (fun k=>∀ z:M,(x*·)^[k] z=x^k*z) ?_ ?_ n y
  · intro z;change z=x^0*z;rw [pow_zero,one_mul]
  · intro k ih z;change (x*·)^[k] (x*z)=x^(k+1)*z
    rw [ih,pow_succ,mul_assoc]
@[to_additive sumPeriodic]
theorem powPeriodic (x:M) : IsPeriodicPt (x*·) n 1 ↔ x^n=1 := by
  change (x*·)^[n] 1=1 ↔ x^n=1
  rw [iterPowDirect,mul_one]
@[to_additive finAddIff]
theorem finMulIff : IsOfFinOrder x ↔ ∃ n:Nat,0<n∧x^n=1 := by
  change (∃ n:Nat,0<n∧IsPeriodicPt (x*·) n 1) ↔ _
  constructor
  · intro ⟨n,hn,h⟩;exact ⟨n,hn,(powPeriodic x).mp h⟩
  · intro ⟨n,hn,h⟩;exact ⟨n,hn,(powPeriodic x).mpr h⟩
@[to_additive finAddExists]
theorem finMulExists (h:IsOfFinOrder x) : ∃ n:Nat,0<n∧x^n=1 := finMulIff.mp h
@[to_additive powAddRecAdd]
theorem powAddRecMul (x:M) (n m:Nat) : x^(n+m)=x^n*x^m := by
  refine propagate (fun k=>x^(n+k)=x^n*x^k) ?_ ?_ m
  · rw [Nat.add_zero,pow_zero,mul_one]
  · intro k ih;rw [Nat.add_succ,pow_succ,ih,pow_succ,mul_assoc]
@[to_additive powMulRecAdd]
theorem powMulRecMul (x:M) (n m:Nat) : x^(n*m)=(x^n)^m := by
  refine propagate (fun k=>x^(n*k)=(x^n)^k) ?_ ?_ m
  · rw [Nat.mul_zero,pow_zero,pow_zero]
  · intro k ih;rw [Nat.mul_succ,powAddRecMul,ih,pow_succ]
@[to_additive zeroSmulRec]
theorem onePowRec (n:Nat) : (1:M)^n=1 := by
  refine propagate (fun k=>(1:M)^k=1) ?_ ?_ n
  · rw [pow_zero]
  · intro k h;rw [pow_succ,h,one_mul]
@[to_additive finAddZero]
theorem finMulOne : IsOfFinOrder (1:M) := finMulIff.mpr ⟨1,Nat.one_pos,onePowRec 1⟩
@[to_additive finAddOfSmul]
theorem finMulOfPow {n:Nat} (h:IsOfFinOrder (a^n)) (hn:n≠0) : IsOfFinOrder a := by
  obtain ⟨m,hm,he⟩:=finMulIff.mp h
  exact finMulIff.mpr ⟨n*m,Nat.mul_pos (Nat.pos_of_ne_zero hn) hm,(powMulRecMul a n m).trans he⟩
@[to_additive finAddSmul]
theorem finMulPow {n:Nat} (h:IsOfFinOrder a) : IsOfFinOrder (a^n) := by
  obtain ⟨m,hm,he⟩:=finMulIff.mp h
  refine finMulIff.mpr ⟨m,hm,?_⟩
  rw [←powMulRecMul,Nat.mul_comm,powMulRecMul,he,onePowRec]
@[to_additive finAddSmulIff]
theorem finMulPowIff {n:Nat} : IsOfFinOrder (a^n) ↔ IsOfFinOrder a ∨ n=0 := by
  cases n with
  | zero=>exact ⟨fun _=>Or.inr rfl,fun _=>(pow_zero a).symm ▸ finMulOne⟩
  | succ k=>exact ⟨fun h=>Or.inl (finMulOfPow h (fun e=>Nat.noConfusion e)),fun h=>h.elim finMulPow (fun e=>False.elim (Nat.noConfusion e))⟩
@[to_additive noFinAddInjective]
theorem noFinMulInjective {x:M} (h:Injective fun n:Nat=>x^n) : ¬IsOfFinOrder x := by
  intro hh
  obtain ⟨n,hn,he⟩:=finMulIff.mp hh
  have e : x^n=x^0 := he.trans (pow_zero x).symm
  exact Nat.ne_of_gt hn (h e)
@[to_additive finAddEqZero]
theorem finMulEqOne [IsMulTorsionFree M] {a:M} (ha:IsOfFinOrder a) : a=1 := by
  obtain ⟨n,hn,he⟩:=finMulIff.mp ha
  exact IsMulTorsionFree.pow_left_injective (Nat.ne_of_gt hn) (he.trans (onePowRec n).symm)
@[to_additive noFinAddTorsion]
theorem noFinMulTorsion [IsMulTorsionFree M] (ha:a≠1) : ¬IsOfFinOrder a := fun h=>ha (finMulEqOne h)
@[to_additive finAddIffZero]
theorem finMulIffOne [IsMulTorsionFree M] (a:M) : IsOfFinOrder a↔a=1 :=
  ⟨finMulEqOne,fun h=>h.symm ▸ finMulOne⟩
@[to_additive homAddFin]
theorem homMulFin {N:Type v} [Monoid N] (f:M→*N) {x:M} (h:IsOfFinOrder x) : IsOfFinOrder (f.toFun x) := by
  have mapPow (n:Nat) : f.toFun (x^n)=(f.toFun x)^n := by
    refine propagate (fun k=>f.toFun (x^k)=(f.toFun x)^k) ?_ ?_ n
    · rw [pow_zero,pow_zero];exact f.map_one'
    · intro k ih;rw [pow_succ,pow_succ];exact (f.map_mul' _ _).trans (congrArg (fun z:N=>z*f.toFun x) ih)
  obtain ⟨n,hn,he⟩:=finMulIff.mp h
  refine finMulIff.mpr ⟨n,hn,?_⟩
  rw [←mapPow,he];exact f.map_one'
@[to_additive homAddFinExact]
theorem homMulFinExact {P:Type u} {Q:Type v} [Monoid P] [Monoid Q] (f:P→*Q) {x:P} (h:IsOfFinOrder x) : IsOfFinOrder (f.toFun x) := homMulFin f h
private theorem mulAddCF (a b c:Nat) : a*(b+c)=a*b+a*c := by
  refine propagate (fun k=>a*(b+k)=a*b+a*k) ?_ ?_ c
  · rw [Nat.add_zero,Nat.mul_zero,Nat.add_zero]
  · intro k h;rw [Nat.add_succ,Nat.mul_succ,h,Nat.mul_succ,Nat.add_assoc]
private theorem mulAssocCF (a b c:Nat) : (a*b)*c=a*(b*c) := by
  refine propagate (fun k=>(a*b)*k=a*(b*k)) ?_ ?_ c
  · rw [Nat.mul_zero,Nat.mul_zero,Nat.mul_zero]
  · intro k h;rw [Nat.mul_succ,Nat.mul_succ,mulAddCF,h]
@[to_additive powEqEvenCore]
theorem powEqEvenMul {p:Nat} (hx:x^p=1) (hp:∃ r:Nat,p=2*r+1) (n:Nat) : ∃ m:Nat,x^n=x^(2*m) := by
  obtain ⟨r,hr⟩:=hp
  have e:2*(r+1)=p+1:=by rw [Nat.mul_succ,hr,Nat.add_assoc]
  have key:x^(2*(r+1))=x:=by rw [e,pow_succ,hx,one_mul]
  refine ⟨(r+1)*n,?_⟩
  rw [←mulAssocCF,powMulRecMul,key]
theorem powEqEvenAdd {P:Type u} [AddMonoid P] {x:P} {p:Nat} (hx:p•x=0) (hp:∃ r:Nat,p=2*r+1) (n:Nat) : ∃ m:Nat,n•x=(2*m)•x := powEqEvenCore hx hp n
end Peanlib.CloudFiniteOrder
