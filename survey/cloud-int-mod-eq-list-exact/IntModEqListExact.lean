import ModeqPort_89db5769f79d04b3
import ModeqPort_cf5130c66e05c95b
import ModeqPort_8c41087a147d475c
import Mathlib.Algebra.BigOperators.ModEq
namespace Peanlib.IntModEqListExact
open Peanlib.SignedCongr
abbrev prodCF (l : List Int) : Int := @List.prod Int Int.instMul ⟨1⟩ l
abbrev sumCF (l : List Int) : Int := @List.sum Int Int.instAdd ⟨0⟩ l
private theorem reflPA (n x : Int) : Int.ModEq n x x :=
  modeq_auto_int_modeq_refl n x
private theorem addPA (n a b c d : Int) (h : Int.ModEq n a b) (k : Int.ModEq n c d) : Int.ModEq n (a+c) (b+d) :=
  modeq_auto_int_modeq_add n a b c d h k
private theorem mulPA (n a b c d : Int) (h : Int.ModEq n a b) (k : Int.ModEq n c d) : Int.ModEq n (a*c) (b*d) :=
  modeq_auto_int_modeq_mul n a b c d h k

theorem prodMapCF {α : Type u} {n : Int} {l : List α} {f g : α → Int}
    (h : ∀ x ∈ l, Int.ModEq n (f x) (g x)) : Int.ModEq n (prodCF (l.map f)) (prodCF (l.map g)) := by
  induction l with
  | nil => exact reflPA n 1
  | cons a l ih =>
    exact mulPA n (f a) (g a) (prodCF (l.map f)) (prodCF (l.map g)) (h a (.head _)) (ih (fun x hx => h x (.tail a hx)))

theorem prodMapOneCF {α : Type u} {n : Int} {l : List α} {f : α → Int}
    (h : ∀ x ∈ l, Int.ModEq n (f x) 1) : Int.ModEq n (prodCF (l.map f)) 1 := by
  induction l with
  | nil => exact reflPA n 1
  | cons a l ih =>
    exact mulPA n (f a) 1 (prodCF (l.map f)) 1 (h a (.head _)) (ih (fun x hx => h x (.tail a hx)))

theorem prodOneCF {n : Int} {l : List Int}
    (h : ∀ x ∈ l, Int.ModEq n x 1) : Int.ModEq n (prodCF l) 1 := by
  induction l with
  | nil => exact reflPA n 1
  | cons a l ih =>
    exact mulPA n a 1 (prodCF l) 1 (h a (.head _)) (ih (fun x hx => h x (.tail a hx)))

theorem sumMapCF {α : Type u} {n : Int} {l : List α} {f g : α → Int}
    (h : ∀ x ∈ l, Int.ModEq n (f x) (g x)) : Int.ModEq n (sumCF (l.map f)) (sumCF (l.map g)) := by
  induction l with
  | nil => exact reflPA n 0
  | cons a l ih =>
    exact addPA n (f a) (g a) (sumCF (l.map f)) (sumCF (l.map g)) (h a (.head _)) (ih (fun x hx => h x (.tail a hx)))

theorem sumMapZeroCF {α : Type u} {n : Int} {l : List α} {f : α → Int}
    (h : ∀ x ∈ l, Int.ModEq n (f x) 0) : Int.ModEq n (sumCF (l.map f)) 0 := by
  induction l with
  | nil => exact reflPA n 0
  | cons a l ih =>
    exact addPA n (f a) 0 (sumCF (l.map f)) 0 (h a (.head _)) (ih (fun x hx => h x (.tail a hx)))

theorem sumZeroCF {n : Int} {l : List Int}
    (h : ∀ x ∈ l, Int.ModEq n x 0) : Int.ModEq n (sumCF l) 0 := by
  induction l with
  | nil => exact reflPA n 0
  | cons a l ih =>
    exact addPA n a 0 (sumCF l) 0 (h a (.head _)) (ih (fun x hx => h x (.tail a hx)))
end Peanlib.IntModEqListExact
#print axioms Peanlib.IntModEqListExact.prodMapCF
#print axioms Peanlib.IntModEqListExact.prodMapOneCF
#print axioms Peanlib.IntModEqListExact.prodOneCF
#print axioms Peanlib.IntModEqListExact.sumMapCF
#print axioms Peanlib.IntModEqListExact.sumMapZeroCF
#print axioms Peanlib.IntModEqListExact.sumZeroCF
