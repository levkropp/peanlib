import WordPort
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Data.Multiset.Fold
namespace Peanlib.CloudMultiFold
open Peanlib.CloudNatCastMapPrime
universe u v

private theorem permFoldr {A:Type u} {B:Type v} (f:A→B→B) (h:∀ x y z,f x (f y z)=f y (f x z))
    {l k:List A} (p:l.Perm k) (b:B) : l.foldr f b=k.foldr f b := by
  induction p with
  | nil => rfl
  | cons a p ih => exact congrArg (f a) ih
  | swap a b l => exact h b a (l.foldr f _)
  | trans p q ih jq => exact ih.trans jq

private theorem permFoldl {A:Type u} {B:Type v} (f:B→A→B) (h:∀ b x y,f (f b x) y=f (f b y) x)
    {l k:List A} (p:l.Perm k) (b:B) : l.foldl f b=k.foldl f b := by
  induction p generalizing b with
  | nil => rfl
  | cons a p ih => exact ih (f b a)
  | swap a c l => exact congrArg (fun z=>l.foldl f z) (h b c a)
  | trans p q ih jq => exact (ih b).trans (jq b)

def cleanFoldr {A:Type u} {B:Type v} (f:A→B→B) [h:LeftCommutative f] (b:B) (s:Multiset A):B :=
  Quot.liftOn s (fun l:List A=>l.foldr f b) (fun _ _ p=>permFoldr f h.left_comm p b)
def cleanFoldl {A:Type u} {B:Type v} (f:B→A→B) [h:RightCommutative f] (b:B) (s:Multiset A):B :=
  Quot.liftOn s (fun l:List A=>l.foldl f b) (fun _ _ p=>permFoldl f h.right_comm p b)

section
variable {A:Type u} (op:A→A→A) [hc:Std.Commutative op] [ha:Std.Associative op]
local instance (priority:=4000) cleanLC : LeftCommutative op := ⟨fun a b c=>by
  rw [←ha.assoc,hc.comm a b,ha.assoc]⟩
local instance (priority:=4000) cleanRC : RightCommutative op := ⟨fun a b c=>by
  rw [ha.assoc,hc.comm b c,←ha.assoc]⟩
private theorem moveHead (l:List A) (a b:A) : op a (l.foldr op b)=l.foldr op (op a b) := by
  have h : ∀ n:Nat,∀ l:List A,l.length=n→∀ a b:A,op a (l.foldr op b)=l.foldr op (op a b) := by
    intro n
    refine propagate (fun n=>∀ l:List A,l.length=n→∀ a b:A,op a (l.foldr op b)=l.foldr op (op a b)) ?_ ?_ n
    · intro l hl a b;cases l with
      | nil=>rfl
      | cons x l=>exact False.elim (Nat.noConfusion hl)
    · intro k ih l hl a b;cases l with
      | nil=>exact False.elim (Nat.noConfusion hl)
      | cons x l=>
        change op a (op x (l.foldr op b))=op x (l.foldr op (op a b))
        rw [←ha.assoc,hc.comm a x,ha.assoc,ih l (Nat.succ.inj hl) a b]
  exact h l.length l rfl a b
private theorem listDual (l:List A) (b:A) : l.foldr op b=l.foldl op b := by
  have h : ∀ n:Nat,∀ l:List A,l.length=n→∀ b:A,l.foldr op b=l.foldl op b := by
    intro n
    refine propagate (fun n=>∀ l:List A,l.length=n→∀ b:A,l.foldr op b=l.foldl op b) ?_ ?_ n
    · intro l hl b;cases l with
      | nil=>rfl
      | cons x l=>exact False.elim (Nat.noConfusion hl)
    · intro k ih l hl b;cases l with
      | nil=>exact False.elim (Nat.noConfusion hl)
      | cons a l=>
        change op a (l.foldr op b)=l.foldl op (op b a)
        rw [moveHead op l a b, hc.comm a b,ih l (Nat.succ.inj hl)]
  exact h l.length l rfl b
theorem coeFoldLeft (b:A) (l:List A) : cleanFoldr op b (l:Multiset A)=l.foldl op b := listDual op l b
theorem foldEqLeft (b:A) (s:Multiset A) : cleanFoldr op b s=cleanFoldl op b s :=
  Quot.inductionOn s fun l=>listDual op l b
end

section
variable {A:Type u} [m:CommMonoid A]
local instance (priority:=4000) cleanMono : Monoid A := m.toMonoid
local instance (priority:=4000) cleanCm : Std.Commutative ((·*·):A→A→A) := ⟨mul_comm⟩
local instance (priority:=4000) cleanAs : Std.Associative ((·*·):A→A→A) := ⟨mul_assoc⟩
local instance (priority:=4000) cleanLM : LeftCommutative ((·*·):A→A→A) := cleanLC (·*·)
local instance (priority:=4000) cleanRM : RightCommutative ((·*·):A→A→A) := cleanRC (·*·)
theorem prodEqLeft (s:Multiset A) : cleanFoldr ((·*·):A→A→A) (1:A) s=cleanFoldl ((·*·):A→A→A) (1:A) s := foldEqLeft ((·*·):A→A→A) 1 s
end
section
variable {A:Type u} [m:AddCommMonoid A]
local instance (priority:=4000) cleanAM : AddMonoid A := m.toAddMonoid
local instance (priority:=4000) cleanCmAdd : Std.Commutative ((·+·):A→A→A) := ⟨add_comm⟩
local instance (priority:=4000) cleanAsAdd : Std.Associative ((·+·):A→A→A) := ⟨add_assoc⟩
local instance (priority:=4000) cleanLA : LeftCommutative ((·+·):A→A→A) := cleanLC (·+·)
local instance (priority:=4000) cleanRA : RightCommutative ((·+·):A→A→A) := cleanRC (·+·)
theorem sumEqLeft (s:Multiset A) : cleanFoldr ((·+·):A→A→A) (0:A) s=cleanFoldl ((·+·):A→A→A) (0:A) s := foldEqLeft ((·+·):A→A→A) 0 s
end
end Peanlib.CloudMultiFold
