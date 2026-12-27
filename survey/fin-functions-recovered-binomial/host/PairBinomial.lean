import Mathlib.Data.Nat.Choose.Multinomial
import PeanlibPure
namespace Peanlib.PairBinomial
universe u
open Peanlib.Compare
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def pairList {A:Type u} [DecidableEq A] (a b:A) : List A := List.insert a [b]
def pairBinomial {A:Type u} [DecidableEq A] (f:A→Nat) (a b:A) : Nat :=
  facNat (((pairList a b).map f).foldr Nat.add 0) /
    (((pairList a b).map (fun j => facNat (f j))).foldr Nat.mul 1)
def updateCF {A:Type u} [DecidableEq A] (f:A→Nat) (a:A) (v:Nat) (j:A) : Nat :=
  if h:j=a then @Eq.ndrec A a (fun _=>Nat) v j h.symm else f j

theorem pairListNe {A:Type u} [DecidableEq A] {a b:A} (h:a≠b):
    pairList a b=[a,b] := by
  unfold pairList List.insert
  change (if (decide (a=b) || false) = true then [b] else a::[b])=[a,b]
  rw [decide_eq_false h]
  rfl
theorem pairValue {A:Type u} [DecidableEq A] (f:A→Nat) {a b:A}(h:a≠b):
    pairBinomial f a b=chooseNat (f a+f b) (f a) := by
  unfold pairBinomial
  rw [pairListNe h]
  change facNat (f a+(f b+0))/(facNat (f a)*(facNat (f b)*1))=_
  rw [Nat.add_zero,Nat.mul_one]
  have hsub:(f a+f b)-f a=f b := Peanlib.Compare.undo _ _
  exact ((Peanlib.Checked.nat_choose_eq_factorial_div_factorial.original (f a+f b) (f a) (Nat.le_add_right _ _)).trans (congrArg (fun n=>facNat (f a+f b)/(facNat (f a)*facNat n)) hsub)).symm

theorem updateSame {A:Type u}[DecidableEq A](f:A→Nat)(a:A)(x:Nat) : updateCF f a x a=x := by
  unfold updateCF;exact dif_pos rfl
theorem updateOther {A:Type u}[DecidableEq A](f:A→Nat){a b:A}(x:Nat)(h:b≠a) : updateCF f a x b=f b := by
  unfold updateCF;exact dif_neg h

theorem exact_binomial_eq_choose {A:Type u} (f:A→Nat) {a b:A}[DecidableEq A](h:a≠b):
    pairBinomial f a b=chooseNat (f a+f b) (f a) := pairValue f h
theorem exact_binomial_spec {A:Type u}(f:A→Nat){a b:A}[DecidableEq A](h:a≠b):
    facNat (f a)*facNat (f b)*pairBinomial f a b=facNat (f a+f b) := by
  rw [pairValue f h]
  calc
    _=chooseNat (f a+f b) (f a)*(facNat (f a)*facNat (f b)) := Nat.mul_comm _ _
    _=chooseNat (f a+f b) (f a)*(facNat (f b)*facNat (f a)) := congrArg (_*·) (Nat.mul_comm _ _)
    _=chooseNat (f a+f b) (f a)*facNat (f b)*facNat (f a) := (Peanlib.Compare.mulAssoc _ _ _).symm
    _=facNat (f a+f b) := by
      rw [Nat.add_comm (f a) (f b)]
      exact Peanlib.Checked.nat_add_choose_mul_factorial_mul_factorial.original (f b) (f a)

theorem exact_binomial_one {A:Type u}(f:A→Nat){a b:A}[DecidableEq A](h:a≠b)(h1:f a=1):
    pairBinomial f a b=(f b).succ := by
  rw [pairValue f h,h1,Nat.add_comm 1 (f b)]
  exact Peanlib.Checked.nat_choose_one_right.original _

theorem exact_binomial_succ_succ {A:Type u}(f:A→Nat){a b:A}[DecidableEq A](h:a≠b):
    pairBinomial (updateCF (updateCF f a (f a).succ) b (f b).succ) a b =
     pairBinomial (updateCF f a (f a).succ) a b+pairBinomial (updateCF f b (f b).succ) a b := by
  rw [pairValue _ h,pairValue _ h,pairValue _ h]
  rw [updateOther (updateCF f a (f a).succ) (f b).succ h,updateSame (updateCF f a (f a).succ) b,updateSame f a,
    updateOther f (f a).succ (fun e=>h e.symm),updateOther f (f b).succ h,updateSame f b]
  simp only [Nat.succ_add,Nat.add_succ]
  have e := Peanlib.Checked.nat_choose_succ_succ.original (f a+f b).succ (f a)
  exact e.trans (Nat.add_comm _ _)

theorem exact_succ_mul_binomial {A:Type u}(f:A→Nat){a b:A}[DecidableEq A](h:a≠b):
    (f a+f b).succ*pairBinomial f a b =
      (f a).succ*pairBinomial (updateCF f a (f a).succ) a b := by
  rw [pairValue _ h,pairValue _ h,updateSame,updateOther _ _ (fun e=>h e.symm),Nat.succ_add]
  exact (Peanlib.Checked.nat_add_one_mul_choose_eq.original _ _).trans (Nat.mul_comm _ _)
end Peanlib.PairBinomial
#print axioms Peanlib.PairBinomial.exact_binomial_eq_choose
#print axioms Peanlib.PairBinomial.exact_binomial_spec
#print axioms Peanlib.PairBinomial.exact_binomial_one
#print axioms Peanlib.PairBinomial.exact_binomial_succ_succ
#print axioms Peanlib.PairBinomial.exact_succ_mul_binomial
