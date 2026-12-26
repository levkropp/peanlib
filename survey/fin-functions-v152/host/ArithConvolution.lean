import AntidiagonalDivisorFoldExact
import Mathlib.NumberTheory.ArithmeticFunction.Zeta
namespace Peanlib.ArithConvolution
open Peanlib.AntidiagonalDivisorFold Peanlib.PrimeDivisorFold
universe u v

def zCF (n : Nat) : Nat := if n = 0 then 0 else 1

theorem scalarLeft {R : Type u} {M : Type v} [Semiring R] [AddCommMonoid M] [MulAction R M]
    (f : Nat → M) (n : Nat) :
    antiS (fun a b => (Nat.cast (zCF a) : R) • f b) (antiList n) = foldS f (divList n) := by
  rw [antiSumSwap certProduct certInv certStrict]
  unfold foldS
  apply congrArg List.sum
  apply mapEqOn
  intro d hd
  have hn : n ≠ 0 := by
    have h := (divMem n d).mp hd
    exact Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_trans h.1 h.2.1))
  have q := quotientData certInv hn hd
  have hq : n/d ≠ 0 := by
    exact Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one ((divMem n (n/d)).mp q.1).1)
  unfold zCF
  rw [if_neg hq, Nat.cast_one, one_smul]


theorem exactCoeSmul {R : Type u} {M : Type v} [Semiring R] [AddCommMonoid M] [MulAction R M]
    {f : @ZeroHom Nat M ⟨0⟩ inferInstance} {x : Nat} :
    antiS (fun a b => (Nat.cast (zCF a) : R) • f.toFun b) (antiList x) = foldS (fun i => f.toFun i) (divList x) :=
  scalarLeft (R:=R) (fun i => f.toFun i) x

theorem exactConditional {R : Type u} {M : Type v} [Semiring R] [AddCommMonoid M] [MulAction R M]
    {f : @ZeroHom Nat M ⟨0⟩ inferInstance} {x : Nat} :
    antiS (fun a b => if a = 0 then (0 : R) • f.toFun b else f.toFun b) (antiList x) = foldS (fun i => f.toFun i) (divList x) := by
  rw [antiSumSwap certProduct certInv certStrict]
  unfold foldS
  apply congrArg List.sum
  apply mapEqOn
  intro d hd
  have h := (divMem x d).mp hd
  have hn : x ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_trans h.1 h.2.1))
  have q := quotientData certInv hn hd
  have hq : x/d ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one ((divMem x (x/d)).mp q.1).1)
  exact if_neg hq

theorem exactCoeLeft {R : Type u} [Semiring R] {f : @ZeroHom Nat R ⟨0⟩ inferInstance} {x : Nat} :
    antiS (fun a b => (Nat.cast (zCF a) : R) * f.toFun b) (antiList x) = foldS (fun i => f.toFun i) (divList x) := by
  rw [antiSumSwap certProduct certInv certStrict]
  unfold foldS
  apply congrArg List.sum
  apply mapEqOn
  intro d hd
  have h := (divMem x d).mp hd
  have hn : x ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_trans h.1 h.2.1))
  have q := quotientData certInv hn hd
  have hq : x/d ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one ((divMem x (x/d)).mp q.1).1)
  unfold zCF
  rw [if_neg hq, Nat.cast_one, one_mul]

theorem exactCoeRight {R : Type u} [Semiring R] {f : @ZeroHom Nat R ⟨0⟩ inferInstance} {x : Nat} :
    antiS (fun a b => f.toFun a * (Nat.cast (zCF b) : R)) (antiList x) = foldS (fun i => f.toFun i) (divList x) := by
  rw [antiSum certProduct]
  unfold foldS
  apply congrArg List.sum
  apply mapEqOn
  intro d hd
  have h := (divMem x d).mp hd
  have hn : x ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_trans h.1 h.2.1))
  have q := quotientData certInv hn hd
  have hq : x/d ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one ((divMem x (x/d)).mp q.1).1)
  unfold zCF
  rw [if_neg hq, Nat.cast_one, mul_one]

theorem cleanMulAssoc (a b c:Nat):a*b*c=a*(b*c):=by
 induction c with
 | zero=>rfl
 | succ c ih=>rw [Nat.mul_succ,Nat.mul_succ b,Nat.mul_add,ih]
theorem cleanAddMul (a b c:Nat):(a+b)*c=a*c+b*c:=
 (Nat.mul_comm _ _).trans ((Nat.mul_add c a b).trans ((congrArg (fun x=>x+c*b) (Nat.mul_comm c a)).trans (congrArg (fun x=>a*c+x) (Nat.mul_comm c b))))
@[instance_reducible] def cleanSemiring : Semiring Nat where
 add := Nat.add
 add_assoc := Nat.add_assoc
 zero := 0
 zero_add := Nat.zero_add
 add_zero := Nat.add_zero
 nsmul := fun n x=>n*x
 nsmul_zero := Nat.zero_mul
 nsmul_succ := Nat.succ_mul
 add_comm := Nat.add_comm
 mul := Nat.mul
 mul_assoc := cleanMulAssoc
 one := 1
 one_mul := Nat.one_mul
 mul_one := Nat.mul_one
 npow := fun n x=>Nat.pow x n
 npow_zero := fun _=>rfl
 npow_succ := fun _ _=>rfl
 zero_mul := Nat.zero_mul
 mul_zero := Nat.mul_zero
 left_distrib := Nat.mul_add
 right_distrib := cleanAddMul
 natCast := id
 natCast_zero := rfl
 natCast_succ := fun _=>rfl

theorem exactNatLeft {f : @ZeroHom Nat Nat ⟨0⟩ ⟨0⟩} {x : Nat} :
    @antiS Nat cleanSemiring.toNonAssocSemiring.toAddCommMonoidWithOne.toAddCommMonoid (fun a b => zCF a * f.toFun b) (antiList x) =
    @foldS Nat cleanSemiring.toNonAssocSemiring.toAddCommMonoidWithOne.toAddCommMonoid (fun i => f.toFun i) (divList x) :=
  @exactCoeLeft Nat cleanSemiring f x

theorem exactNatRight {f : @ZeroHom Nat Nat ⟨0⟩ ⟨0⟩} {x : Nat} :
    @antiS Nat cleanSemiring.toNonAssocSemiring.toAddCommMonoidWithOne.toAddCommMonoid (fun a b => f.toFun a * zCF b) (antiList x) =
    @foldS Nat cleanSemiring.toNonAssocSemiring.toAddCommMonoidWithOne.toAddCommMonoid (fun i => f.toFun i) (divList x) :=
  @exactCoeRight Nat cleanSemiring f x
theorem exactMulOne {R : Type u} [Semiring R] {f g : @ZeroHom Nat R ⟨0⟩ inferInstance} :
    antiS (fun a b => f.toFun a * g.toFun b) (antiList 1) = f.toFun 1 * g.toFun 1 := by
  rw [antiSum certProduct]
  change f.toFun 1 * g.toFun 1 + 0 = f.toFun 1 * g.toFun 1
  exact add_zero _
end Peanlib.ArithConvolution
#print axioms Peanlib.ArithConvolution.exactCoeSmul
#print axioms Peanlib.ArithConvolution.exactConditional
#print axioms Peanlib.ArithConvolution.exactCoeLeft
#print axioms Peanlib.ArithConvolution.exactCoeRight
#print axioms Peanlib.ArithConvolution.exactNatLeft
#print axioms Peanlib.ArithConvolution.exactNatRight





#print axioms Peanlib.ArithConvolution.exactMulOne

