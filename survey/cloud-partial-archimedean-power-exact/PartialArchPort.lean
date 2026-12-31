import WordPort
import Mathlib.Algebra.Order.Archimedean.Basic
set_option linter.unusedSectionVars false
namespace Peanlib.CloudPartialArch
open Peanlib.CloudNatCastMapPrime
universe u
variable {R:Type u} [s:Semiring R] [o:PartialOrder R] [r:IsStrictOrderedRing R]
local instance (priority:=4000) cleanPre : Preorder R := o.toPreorder
local instance (priority:=4000) cleanLE : LE R := o.toPreorder.toLE
local instance (priority:=4000) cleanLT : LT R := o.toPreorder.toLT
local instance (priority:=4000) cleanAW : AddMonoidWithOne R := s.toNonAssocSemiring.toAddCommMonoidWithOne.toAddMonoidWithOne
local instance (priority:=4000) cleanNatCast : NatCast R := cleanAW.toNatCast
local instance (priority:=4000) cleanZeroOne : ZeroLEOneClass R := r.toZeroLEOneClass
local instance (priority:=4000) cleanPosStrict : PosMulStrictMono R := r.toPosMulStrictMono
local instance (priority:=4000) cleanMulStrict : MulPosStrictMono R := r.toMulPosStrictMono
local instance (priority:=4000) cleanAddOrd : IsOrderedAddMonoid R := r.toIsOrderedCancelAddMonoid.toIsOrderedAddMonoid
local instance (priority:=4000) cleanRightStrict : AddRightStrictMono R := ⟨by
  intro c a b h
  have d: a≤b ∧ ¬b≤a := (o.toPreorder.lt_iff_le_not_ge a b).mp h
  apply (o.toPreorder.lt_iff_le_not_ge (a+c) (b+c)).mpr
  exact ⟨r.toIsOrderedCancelAddMonoid.toIsOrderedAddMonoid.add_le_add_left a b d.1 c,
    fun e=>d.2 (r.toIsOrderedCancelAddMonoid.le_of_add_le_add_right c b a e)⟩⟩
local instance (priority:=4000) cleanLeftReflect : AddLeftReflectLT R := ⟨by
  intro c a b h
  have h' : a+c < b+c := by rw [add_comm a c,add_comm b c]; exact h
  have d:(a+c)≤(b+c) ∧ ¬(b+c)≤(a+c) := (o.toPreorder.lt_iff_le_not_ge (a+c) (b+c)).mp h'
  apply (o.toPreorder.lt_iff_le_not_ge a b).mpr
  exact ⟨r.toIsOrderedCancelAddMonoid.le_of_add_le_add_right c a b d.1,
    fun e=>d.2 (r.toIsOrderedCancelAddMonoid.toIsOrderedAddMonoid.add_le_add_left b a e c)⟩⟩
local instance (priority:=4000) cleanOneNZ : NeZero (1:R) := ⟨by
  intro e
  obtain ⟨a,b,h⟩:=r.toNontrivial.exists_pair_ne
  have zeroAll (x:R):x=0:=by
    calc x=x*1:=(mul_one x).symm
      _=x*0:=congrArg (fun z:R=>x*z) e
      _=0:=mul_zero x
  exact h ((zeroAll a).trans (zeroAll b).symm)⟩
private theorem castPositive (n:Nat) : 0 < ((n+1:Nat):R) := by
  refine propagate (fun n=>0 < ((n+1:Nat):R)) ?_ ?_ n
  · rw [Nat.zero_add,Nat.cast_one];exact zero_lt_one
  · intro k ih
    rw [Nat.cast_succ]
    have h := add_lt_add_right (show 0<(1:R) from zero_lt_one) (((k+1:Nat):R))
    rw [add_zero] at h
    exact ih.trans h
private theorem nsmulCast (n:Nat) (a:R) : n • a = (n:R)*a := by
  refine propagate (fun n=> n • a = (n:R)*a) ?_ ?_ n
  · rw [zero_nsmul,Nat.cast_zero,zero_mul]
  · intro k ih
    rw [succ_nsmul,ih,Nat.cast_succ,add_mul,one_mul]
private theorem mulStep (n:Nat) (a:R) :
    (1+(n:R)*a)*(1+a)=1+((n+1:Nat):R)*a+((n:R)*a*a) := by
  rw [Nat.cast_succ]
  rw [add_mul,add_mul,one_mul,mul_add,mul_one,one_mul]
  rw [add_assoc,add_left_comm a ((n:R)*a),←add_assoc ((n:R)*a) a,←add_assoc]
private theorem compareStep (a:R) (ha:0<a) (n:Nat) :
    (1+((n+1:Nat):R)*a=(1+(n:R)*a)*(1+a)) ∨
    (1+((n+1:Nat):R)*a<(1+(n:R)*a)*(1+a)) := by
  rw [mulStep]
  cases n with
  | zero => left;rw [Nat.cast_zero,zero_mul,zero_mul,add_zero]
  | succ n =>
    right
    have hp : 0<((n+1:Nat):R)*a*a := mul_pos (mul_pos (castPositive n) ha) ha
    have h := add_lt_add_right hp (1+((n+1+1:Nat):R)*a)
    rw [add_zero] at h
    exact h
private theorem bernoulliCompare (a:R) (ha:0<a) (n:Nat) :
    (1+(n:R)*a=(1+a)^n) ∨ (1+(n:R)*a<(1+a)^n) := by
  have hbase:0<1+a := by
    have h := add_lt_add_right ha (1:R)
    rw [add_zero] at h
    exact (show 0<(1:R) from zero_lt_one).trans h
  refine propagate (fun n=>(1+(n:R)*a=(1+a)^n) ∨ (1+(n:R)*a<(1+a)^n)) ?_ ?_ n
  · left;rw [Nat.cast_zero,zero_mul,add_zero,pow_zero]
  · intro k ih
    rw [pow_succ]
    have hs := compareStep a ha k
    rcases ih with he|hlt
    · rw [←he];exact hs
    · have ht:=mul_lt_mul_of_pos_right hlt hbase
      rcases hs with he|hl
      · right;exact he ▸ ht
      · right;exact hl.trans ht
variable [Archimedean R]
theorem posUnbounded {y:R} (x:R) (hy:0<y) : ∃ n:Nat,x<(y+1)^n := by
  obtain ⟨n,h⟩:=Archimedean.arch x hy
  rw [nsmulCast] at h
  have hp : (n:R)*y < 1+(n:R)*y := by
    have h := add_lt_add_right (show 0<(1:R) from zero_lt_one) ((n:R)*y)
    rw [add_zero,add_comm ((n:R)*y) 1] at h
    exact h
  refine ⟨n,?_⟩
  rw [add_comm y 1]
  have h' := lt_of_le_of_lt h hp
  rcases bernoulliCompare y hy n with he|hl
  · rw [←he];exact h'
  · exact h'.trans hl

theorem unbounded {y:R} [ExistsAddOfLE R] (x:R) (hy1:1<y) : ∃ n:Nat,x<y^n := by
  obtain ⟨z,hz,e⟩:=exists_pos_add_of_lt' hy1
  rw [←e,add_comm 1 z]
  exact posUnbounded x hz
end Peanlib.CloudPartialArch
