import CastMapPrimePort
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Factorial.Cast
namespace Peanlib.CloudDigitFold
open Peanlib.CloudNatCastMapPrime
universe u
private theorem listLengthInd {P:List Nat→Prop} (hn:P []) (hs:∀ d l, P l→P (d::l)) (L:List Nat) : P L := by
  refine propagate (fun n=>∀ l:List Nat, l.length=n→P l) ?_ ?_ L.length L rfl
  · intro l h
    cases l with
    | nil=>exact hn
    | cons d l=>cases h
  · intro n ih l h
    cases l with
    | nil=>cases h
    | cons d l=>
      exact hs d l (ih l (Nat.succ.inj h))
theorem foldrDigits {A:Type u} [Semiring A] (b:A) (L:List Nat) :
    Nat.ofDigits b L=List.foldr (fun x y=>↑x+b*y) 0 L := by
  refine listLengthInd (P:=fun l=>Nat.ofDigits b l=List.foldr (fun x y=>↑x+b*y) 0 l) rfl ?_ L
  intro d l h
  change ↑d+b*Nat.ofDigits b l=↑d+b*List.foldr (fun x y=>↑x+b*y) 0 l
  exact congrArg (fun x=>↑d+b*x) h
private theorem castAddCF {A:Type u} [AddMonoidWithOne A] (m n:Nat) :
    ((m+n:Nat):A)=(m:A)+n := by
  refine propagate (fun k=>((m+k:Nat):A)=(m:A)+k) ?_ ?_ n
  · rw [Nat.add_zero,Nat.cast_zero,add_zero]
  · intro k ih
    rw [Nat.add_succ,Nat.cast_succ,ih,Nat.cast_succ,add_assoc]
private theorem castMulCF {A:Type u} [NonAssocSemiring A] (m n:Nat) :
    ((m*n:Nat):A)=(m:A)*n := by
  refine propagate (fun k=>((m*k:Nat):A)=(m:A)*k) ?_ ?_ n
  · rw [Nat.mul_zero,Nat.cast_zero,mul_zero]
  · intro k ih
    rw [Nat.mul_succ,castAddCF,ih,Nat.cast_succ,mul_add,mul_one]
theorem cleanMulAssoc (a b c : Nat) : a*b*c=a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ,Nat.mul_succ b,Nat.mul_add,ih]

theorem cleanAddMul (a b c : Nat) : (a+b)*c=a*c+b*c :=
  (Nat.mul_comm _ _).trans ((Nat.mul_add c a b).trans
    ((congrArg (fun x => x+c*b) (Nat.mul_comm c a)).trans (congrArg (fun x => a*c+x) (Nat.mul_comm c b))))

@[instance_reducible] def cleanSemiring : Semiring Nat where
  add := Nat.add
  add_assoc := Nat.add_assoc
  zero := 0
  zero_add := Nat.zero_add
  add_zero := Nat.add_zero
  nsmul := fun n x => n*x
  nsmul_zero := Nat.zero_mul
  nsmul_succ := Nat.succ_mul
  add_comm := Nat.add_comm
  mul := Nat.mul
  mul_assoc := cleanMulAssoc
  one := 1
  one_mul := Nat.one_mul
  mul_one := Nat.mul_one
  npow := fun n x => Nat.pow x n
  npow_zero := fun _x => rfl
  npow_succ := fun _n _x => rfl
  zero_mul := Nat.zero_mul
  mul_zero := Nat.mul_zero
  left_distrib := Nat.mul_add
  right_distrib := cleanAddMul
  natCast := id
  natCast_zero := rfl
  natCast_succ := fun _n => rfl


local instance (priority:=3000) cleanNat : Semiring Nat := cleanSemiring

theorem castDigits (A:Type u) [Semiring A] (b:Nat) (L:List Nat) :
    ((Nat.ofDigits b L:Nat):A)=Nat.ofDigits (b:A) L := by
  refine listLengthInd (P:=fun l=>((Nat.ofDigits b l:Nat):A)=Nat.ofDigits (b:A) l) ?_ ?_ L
  · change ((0:Nat):A)=0
    exact Nat.cast_zero
  · intro d l h
    change ((d+b*Nat.ofDigits b l:Nat):A)=↑d+(b:A)*Nat.ofDigits (b:A) l
    rw [castAddCF,castMulCF,h]
section Ring
variable {A:Type u} [CommRing A]
local instance (priority:=4000) cleanNeg : Neg A := (inferInstance : SubNegMonoid A).toNeg
local instance (priority:=3000) cleanSubNegZero : SubNegZeroMonoid A where
  toSubNegMonoid := inferInstance
  neg_zero := (add_zero (-(0:A))).symm.trans (AddGroup.neg_add_cancel 0)
theorem dvdDigits {a b k:A} (h:k∣a-b) (L:List Nat) :
    k∣Nat.ofDigits a L-Nat.ofDigits b L := by
  refine listLengthInd (P:=fun l=>k∣Nat.ofDigits a l-Nat.ofDigits b l) ?_ ?_ L
  · change k∣(0:A)-0
    exact ⟨0,by rw [sub_self,mul_zero]⟩
  · intro d l ih
    change k∣(↑d+a*Nat.ofDigits a l)-(↑d+b*Nat.ofDigits b l)
    let x:=Nat.ofDigits a l
    let y:=Nat.ofDigits b l
    change k∣(↑d+a*x)-(↑d+b*y)
    obtain ⟨u,hu⟩:=h
    obtain ⟨v,hv⟩:=ih
    refine ⟨u*x+b*v,?_⟩
    calc
      (↑d+a*x)-(↑d+b*y) = a*x-b*y := by
        rw [sub_eq_add_neg,sub_eq_add_neg,neg_add_rev]
        calc
          (↑d+a*x)+(-(b*y)+(-↑d)) = (↑d+a*x)+(-↑d+(-(b*y))) := congrArg (fun t=>↑d+a*x+t) (add_comm _ _)
          _ = ((↑d+a*x)+(-↑d))+(-(b*y)) := (add_assoc _ _ _).symm
          _ = ((a*x+↑d)+(-↑d))+(-(b*y)) := congrArg (fun t=>t+(-↑d)+(-(b*y))) (add_comm _ _)
          _ = (a*x+(↑d+(-↑d)))+(-(b*y)) := congrArg (fun t=>t+(-(b*y))) (add_assoc _ _ _)
          _ = a*x+(-(b*y)) := by rw [add_neg_cancel,add_zero]
      _ = (a-b)*x+b*(x-y) := by rw [sub_mul,mul_sub,sub_add_sub_cancel]
      _ = (k*u)*x+b*(k*v) := by rw [hu,hv]
      _ = k*(u*x)+k*(b*v) := by
        rw [mul_assoc k u x, ←mul_assoc b k v, mul_comm b k, mul_assoc k b v]
      _ = k*(u*x+b*v) := (mul_add k (u*x) (b*v)).symm
end Ring
section Factor
variable (S:Type u) [Ring S]
local instance (priority:=4000) factorNeg : Neg S := (inferInstance:SubNegMonoid S).toNeg
theorem castDescTwo (a:Nat) : ((a.descFactorial 2:Nat):S) = (a:S)*((a:S)-1) := by
  cases a with
  | zero =>
    change ((0:Nat):S)=((0:Nat):S)*(((0:Nat):S)-1)
    rw [Nat.cast_zero,zero_mul]
  | succ k =>
    change ((k*(k.succ*1):Nat):S)=(k.succ:S)*((k.succ:S)-1)
    rw [Nat.mul_one,Nat.mul_comm k k.succ,castMulCF,Nat.cast_succ]
    have h : (k:S)+1-1=(k:S) := by
      rw [sub_eq_add_neg,add_assoc]
      have e : (1:S)+ -(1:S)=0 := (add_comm _ _).trans (AddGroup.neg_add_cancel 1)
      rw [e,add_zero]
    rw [h]
end Factor

end Peanlib.CloudDigitFold
