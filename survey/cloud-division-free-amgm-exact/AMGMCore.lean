import CompareTagExact
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
namespace Peanlib.CloudAMGM
open Peanlib.CompareTagExact
universe u
variable {A:Type u} [l:LinearOrder A]
local instance (priority:=3000) suppliedPartial : PartialOrder A := l.toPartialOrder
local instance (priority:=3000) suppliedPreorder : Preorder A := l.toPartialOrder.toPreorder
local instance (priority:=3000) suppliedLE : LE A := l.toPartialOrder.toPreorder.toLE
local instance (priority:=3000) suppliedLT : LT A := l.toPartialOrder.toPreorder.toLT
local instance (priority:=3000) suppliedDecLE : DecidableLE A := l.toDecidableLE
local instance (priority:=3000) suppliedDecLT : DecidableLT A := l.toDecidableLT
local instance (priority:=4000) cleanNeZeroSucc (n:Nat) : NeZero n.succ := ⟨fun h=>Nat.noConfusion h⟩
private theorem tri (a b:A) : a<b∨a=b∨b<a := by
  cases h:cmp a b with
  | lt=>exact Or.inl ((cmpLtIffCF a b).mp h)
  | eq=>exact Or.inr (Or.inl ((cmpEqIffCF a b).mp h))
  | gt=>exact Or.inr (Or.inr ((cmpGtIffCF a b).mp h))
private theorem totalPA (a b:A) : a≤b∨b≤a := by
  obtain h|h|h:=tri a b
  · exact Or.inl h.le
  · exact Or.inl (le_of_eq h)
  · exact Or.inr h.le
private theorem rightWeak {A:Type u} [Semiring A] [l:LinearOrder A] [MulPosStrictMono A] {a b d:A} (hd:0≤d) (h:a≤b) : a*d≤b*d := by
  obtain e|e|e:=tri d 0
  · exact False.elim (not_le_of_gt e hd)
  · subst d;rw [mul_zero,mul_zero]
  · obtain q|q|q:=tri a b
    · exact (MulPosStrictMono.mul_lt_mul_of_pos_right e q).le
    · rw [q]
    · exact False.elim (not_le_of_gt q h)
private theorem addL {A:Type u} [Add A] [LE A] [AddLeftMono A] (x:A) {a b:A} (h:a≤b) : x+a≤x+b := CovariantClass.elim (μ:=fun x y:A=>x+y) (r:=(·≤·)) x h
private theorem twoVal {A:Type u} [Semiring A] : (2:A)=1+1 := by
  change ((2:Nat):A)=1+1
  rw [Nat.cast_succ,Nat.cast_one]
private theorem fourVal {A:Type u} [Semiring A] : (4:A)=2+2 := by
  change ((4:Nat):A)=((2:Nat):A)+((2:Nat):A)
  rw [Nat.cast_succ,Nat.cast_succ]
  have h : ((2:Nat):A)=(1:A)+1 := twoVal
  rw [h,add_assoc]
private theorem rearrange {A:Type u} [CommSemiring A] [l:LinearOrder A] [ExistsAddOfLE A] [MulPosStrictMono A] [AddLeftReflectLE A] [AddLeftMono A] {a b:A} (h:a≤b) : a*b+b*a≤a*a+b*b := by
  obtain ⟨t,ht⟩:=ExistsAddOfLE.exists_add_of_le h
  have ht' : 0≤t := by
    apply AddLeftReflectLE.le_of_add_le_add_left (a:=a)
    rw [add_zero,←ht]
    exact h
  have he : a*t≤b*t := rightWeak ht' h
  calc
    a*b+b*a = (a*a+a*t)+b*a := by
      exact congrArg (fun q=>q+b*a) ((congrArg (fun q=>a*q) ht).trans (mul_add _ _ _))
    _ = a*a+(a*t+b*a) := add_assoc _ _ _
    _ = a*a+(b*a+a*t) := congrArg (fun x=>a*a+x) (add_comm _ _)
    _ = (a*a+b*a)+a*t := (add_assoc _ _ _).symm
    _ ≤ (a*a+b*a)+b*t := addL _ he
    _ = a*a+(b*a+b*t) := add_assoc _ _ _
    _ = a*a+b*b := by rw [←mul_add,←ht]
theorem amgmTwo {A:Type u} [CommSemiring A] [l:LinearOrder A] [ExistsAddOfLE A] [MulPosStrictMono A] [AddLeftReflectLE A] [AddLeftMono A] (a b:A) : 2*a*b≤a^2+b^2 := by
  have e : 2*a*b=a*b+b*a := by
    rw [twoVal,add_mul,one_mul,add_mul,mul_comm a b]
  rw [e,pow_two,pow_two]
  obtain h|h:=totalPA a b
  · exact rearrange h
  · have k:=rearrange h
    rw [add_comm (b*a),add_comm (b*b)] at k
    exact k
theorem amgmFour {A:Type u} [CommSemiring A] [l:LinearOrder A] [ExistsAddOfLE A] [MulPosStrictMono A] [AddLeftReflectLE A] [AddLeftMono A] (a b:A) : 4*a*b≤(a+b)^2 := by
  calc
    4*a*b=2*a*b+2*a*b := by rw [fourVal,add_mul,add_mul]
    _ ≤ 2*a*b+(a^2+b^2) := addL _ (amgmTwo a b)
    _ =(a+b)^2 := by
      rw [twoVal,add_mul,one_mul,add_mul,pow_two,pow_two,pow_two,mul_add,add_mul,add_mul]
      calc
        (a*b+a*b)+(a*a+b*b) = ((a*b+a*b)+a*a)+b*b := (add_assoc _ _ _).symm
        _ = (a*a+(a*b+a*b))+b*b := congrArg (fun x=>x+b*b) (add_comm _ _)
        _ = ((a*a+a*b)+a*b)+b*b := congrArg (fun x=>x+b*b) (add_assoc _ _ _).symm
        _ = (a*a+a*b)+(a*b+b*b) := add_assoc _ _ _
        _ = (a*a+b*a)+(a*b+b*b) := congrArg (fun x=>(a*a+x)+(a*b+b*b)) (mul_comm a b)
end Peanlib.CloudAMGM
