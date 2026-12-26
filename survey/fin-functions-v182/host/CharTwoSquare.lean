import CharBinomial
import Mathlib.Algebra.CharP.Two
namespace Peanlib.CharTwoSquare
open Peanlib.ScopeListSum Peanlib.PrimorialChooseView Peanlib.NoncommBinomial Peanlib.NoncommBinomialFactor Peanlib.CharBinomial
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem primeTwoCF : factorPrime 2 := by
  constructor
  · intro h;exact Nat.noConfusion (Nat.succ.inj ((factorUnitOne 2).mp h))
  · intro a b e
    change 2=a*b at e
    cases a with
    | zero=>exact False.elim (Nat.noConfusion (e.trans (Nat.zero_mul b)))
    | succ a=>
      cases a with
      | zero=>exact Or.inl ((factorUnitOne 1).mpr rfl)
      | succ a=>
        cases b with
        | zero=>exact False.elim (Nat.noConfusion (e.trans (Nat.mul_zero _)))
        | succ b=>
          cases b with
          | zero=>exact Or.inr ((factorUnitOne 1).mpr rfl)
          | succ b=>
            have h:4≤a.succ.succ*b.succ.succ:=Nat.mul_le_mul (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le a))) (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le b)))
            have k:4≤2:=e.symm ▸ h
            exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ k)))

theorem exact_add_sq {R:Type u}[CommSemiring R][CharP R 2](x y:R) : (x+y)^2=x^2+y^2 := by
  letI : Fact (factorPrime 2):=⟨primeTwoCF⟩
  exact exact_add_pow_char x y 2

theorem powTwo {R:Type u}[Monoid R](x:R) : x^2=x*x := (pow_succ x 1).trans (congrArg (·*x) (pow_one x))
theorem exact_add_mul_self {R:Type u}[CommSemiring R][CharP R 2](x y:R) : (x+y)*(x+y)=x*x+y*y :=
  (powTwo (x+y)).symm.trans ((exact_add_sq x y).trans (congr2 (·+·) (powTwo x) (powTwo y)))

def listSum {R:Type u}[AddMonoid R](l:List R) : R := l.foldr (·+·) 0
theorem exact_list_sum_sq {R:Type u}[CommSemiring R][CharP R 2](l:List R) : (listSum l)^2=listSum (l.map (fun x:R=>x^2)) := by
  induction l with
  | nil=>exact zero_pow (by decide : (2:Nat)≠0)
  | cons x l ih=>exact (exact_add_sq x (listSum l)).trans (congrArg (x^2+·) ih)
theorem exact_list_sum_mul_self {R:Type u}[CommSemiring R][CharP R 2](l:List R) : listSum l*listSum l=listSum (l.map (fun x:R=>x*x)) := by
  have h:(l.map (fun x:R=>x^2))=(l.map (fun x:R=>x*x)):=by
    induction l with
    | nil=>rfl
    | cons x l ih=>exact congr2 List.cons (powTwo x) ih
  exact (powTwo (listSum l)).symm.trans ((exact_list_sum_sq l).trans (congrArg listSum h))

theorem twoCastMul {R:Type u}[Semiring R](x:R) : ((2:Nat):R)*x=x+x := by
  have e:((2:Nat):R)=1+1:=(castSuccCF (R:=R) 1).trans (congrArg (·+1) Nat.cast_one)
  exact (congrArg (·*x) e).trans ((add_mul _ _ _).trans (congr2 (·+·) (one_mul x) (one_mul x)))
theorem doubleZero {R:Type u}[Semiring R][CharP R 2](x:R) : x+x=0 :=
  (twoCastMul x).symm.trans ((congrArg (·*x) (primeCastZero 2)).trans (zero_mul x))

theorem exact_sq_injective {R:Type u}[CommRing R][CharP R 2][NoZeroDivisors R] : Function.Injective (fun x:R=>x^2) := by
  intro x y h
  have he:(x+y)^2=0:=(exact_add_sq x y).trans ((congrArg (·+y^2) h).trans (doubleZero (y^2)))
  have hm:(x+y)*(x+y)=0:=(powTwo (x+y)).symm.trans he
  have hz:x+y=0:= (eq_zero_or_eq_zero_of_mul_eq_zero hm).elim id id
  exact add_right_cancel (hz.trans (doubleZero y).symm)
theorem exact_sq_inj {R:Type u}[CommRing R][CharP R 2][NoZeroDivisors R]{x y:R} : x^2=y^2 ↔ x=y :=
  ⟨fun h=>exact_sq_injective h,congrArg (fun x:R=>x^2)⟩
theorem exact_alias_sq_injective {R:Type u}[CommRing R][CharP R 2][NoZeroDivisors R] : Function.Injective (fun x:R=>x^2) := exact_sq_injective
theorem exact_alias_sq_inj {R:Type u}[CommRing R][CharP R 2][NoZeroDivisors R]{x y:R} : x^2=y^2 ↔ x=y := exact_sq_inj
end Peanlib.CharTwoSquare
#print axioms Peanlib.CharTwoSquare.primeTwoCF
#print axioms Peanlib.CharTwoSquare.exact_add_sq
#print axioms Peanlib.CharTwoSquare.exact_add_mul_self
#print axioms Peanlib.CharTwoSquare.exact_list_sum_sq
#print axioms Peanlib.CharTwoSquare.exact_list_sum_mul_self
#print axioms Peanlib.CharTwoSquare.exact_sq_injective
#print axioms Peanlib.CharTwoSquare.exact_sq_inj


#print axioms Peanlib.CharTwoSquare.exact_alias_sq_injective
#print axioms Peanlib.CharTwoSquare.exact_alias_sq_inj


