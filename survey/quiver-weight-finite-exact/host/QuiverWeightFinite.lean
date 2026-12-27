-- DRAFT: actual generic original ordered weight statements with full hypotheses.
import QuiverFoldSupport
import Mathlib.Combinatorics.Quiver.Path.Weight
open Peanlib.ScopeListSum Peanlib.MatrixDotFinite Peanlib.QuiverFoldSupport
namespace Peanlib.QuiverWeightFinite
universe u w v
set_option maxHeartbeats 0
set_option maxRecDepth 100000
variable {V:Type u}[Quiver.{v} V]{R:Type w}

-- A finite native list of edge payloads in reverse chronological order.
-- On this list the folded operation is flipped, preserving noncommutative
-- monoid ordering. All original arbitrary edge-label functions retained.
def labelsRevCF (f:∀ {i j:V},(i⟶j)→R){i j:V}(p:Quiver.Path i j):List R :=
  Quiver.Path.rec (motive:=fun _ _=>List R) [] (fun _ e ih=>f e::ih) p

theorem labelsCompCF (f:∀ {i j:V},(i⟶j)→R){a b c:V}(p:Quiver.Path a b)(q:Quiver.Path b c):
    labelsRevCF f (p.comp q)=labelsRevCF f q++labelsRevCF f p := by
  induction q with
  | nil=>rfl
  | cons q e ih=>exact congrArg (List.cons (f e)) ih

theorem labelsLengthCF (f:∀ {i j:V},(i⟶j)→R){a b:V}(p:Quiver.Path a b):
    (labelsRevCF f p).length=p.length := by
  induction p with
  | nil=>rfl
  | cons p e ih=>exact congrArg Nat.succ ih

theorem takeAppendOwnCF {A:Type u}(l r:List A):(l++r).take l.length=l := by
  induction l with
  | nil=>rfl
  | cons x l ih=>exact congrArg (List.cons x) ih

theorem dropAppendOwnCF {A:Type u}(l r:List A):(l++r).drop l.length=r := by
  induction l with
  | nil=>rfl
  | cons x l ih=>exact ih

theorem allLabelsIndexedPA (f:∀ {i j:V},(i⟶j)→R)(P:R→Prop)
    (hw:∀ {i j:V}(e:i⟶j),P (f e)){a b:V}(p:Quiver.Path a b):
    ∀ i:Fin (labelsRevCF f p).length,P ((labelsRevCF f p).get i) := by
  induction p with
  | nil=>intro i;exact False.elim (Nat.not_lt_zero _ i.isLt)
  | cons p e ih=>
    intro i
    obtain ⟨i,hi⟩:=i
    cases i with
    | zero=>exact hw e
    | succ j=>
      exact ih ⟨j,(nLtIff _ _).mp (unshiftC C _ j ((nLtIff _ _).mpr hi))⟩


section CleanWeight
variable [Monoid R]
def weightCF (w : ∀ {i j : V}, (i ⟶ j) → R) : ∀ {i j : V}, Quiver.Path i j → R
  | _, _, .nil => 1
  | _, _, .cons p e => weightCF w p * w e
termination_by i j p => sizeOf p
decreasing_by
  simp only [Quiver.Path.cons.sizeOf_spec]
  apply Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
  rw [← Nat.one_add]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.le_trans (Nat.le_add_right 1 _) (Nat.le_add_right _ _)) _) (Nat.le_add_right _ _)

def weightOfEPsCF (f:V→V→R){i j:V}(p:Quiver.Path i j):R :=
  weightCF (fun {i j} (_:i⟶j)=>f i j) p
end CleanWeight

section CleanFuel
variable [Monoid R]
abbrev Packed := PSigma (fun i:V=>PSigma (fun j:V=>Quiver.Path i j))
def measureCF (s:Packed (V:=V)):Nat:=PSigma.casesOn s (fun i j=>PSigma.casesOn j (fun j p=>sizeOf p))
def stepCF (f:∀{i j:V},(i⟶j)→R)(s:Packed (V:=V)):
    ((y:Packed (V:=V))→measureCF y<measureCF s→R)→R :=
  match s with
  | ⟨a,⟨b,p⟩⟩ =>
    match a,b,p with
    | a,_,.nil=>fun _=>1
    | a,c,.cons p e=>fun r=>r ⟨a,⟨_,p⟩⟩ (by
        change sizeOf p < sizeOf (p.cons e)
        simp only [Quiver.Path.cons.sizeOf_spec]
        apply Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
        rw [←Nat.one_add]
        exact Nat.le_trans (Nat.add_le_add_right (Nat.le_trans (Nat.le_add_right 1 _) (Nat.le_add_right _ _)) _) (Nat.le_add_right _ _)) * f e

theorem fixedShape (f:∀{i j:V},(i⟶j)→R){i j:V}(p:Quiver.Path i j):
    weightCF f p=WellFounded.Nat.fix measureCF (stepCF f) ⟨i,⟨j,p⟩⟩ := by
  delta weightCF weightCF._unary measureCF stepCF
  rfl

theorem goFold (f:∀{i j:V},(i⟶j)→R){i j:V}(p:Quiver.Path i j) (fuel:Nat)
    (h:measureCF ⟨i,⟨j,p⟩⟩<fuel):
    WellFounded.Nat.fix.go measureCF (stepCF f) fuel ⟨i,⟨j,p⟩⟩ h =
      (labelsRevCF f p).foldr (fun x y:R=>y*x) 1 := by
  induction p generalizing fuel with
  | nil =>
    cases fuel with
    | zero=>exact False.elim (Nat.not_lt_zero _ h)
    | succ fuel=>rfl
  | @cons b c p e ih =>
    cases fuel with
    | zero=>exact False.elim (Nat.not_lt_zero _ h)
    | succ fuel=>
      change (WellFounded.Nat.fix.go measureCF (stepCF f) fuel ⟨i,⟨b,p⟩⟩ _)*f e=_
      exact congrArg (fun z:R=>z*f e) (ih fuel _)
end CleanFuel

section Mul
variable [Monoid R]

theorem weightLabelsCF (f:∀ {i j:V},(i⟶j)→R){a b:V}(p:Quiver.Path a b):
    weightCF f p=(labelsRevCF f p).foldr (fun x y=>y*x) 1 := by
  rw [fixedShape]
  delta WellFounded.Nat.fix
  exact goFold f p _ _


-- Actual finite fold split certified by PA index shift/unshift, not merely
-- generic algebraic rewriting or arbitrary carrier specialization.
theorem exact_weight_comp (f:∀ {i j:V},(i⟶j)→R){a b c:V}(p:Quiver.Path a b)(q:Quiver.Path b c):
    weightCF f (p.comp q)=weightCF f p*weightCF f q := by
  let l:=labelsRevCF f q
  let r:=labelsRevCF f p
  have s:=foldSplitPA (fun x y:R=>y*x) 1 mul_one one_mul (fun a b c=>(mul_assoc c b a).symm) (l++r) l.length
  rw [takeAppendOwnCF,dropAppendOwnCF] at s
  rw [weightLabelsCF f (p.comp q),labelsCompCF,weightLabelsCF f p,weightLabelsCF f q]
  exact s.symm

theorem exact_weightOfEPs_comp (f:V→V→R){a b c:V}(p:Quiver.Path a b)(q:Quiver.Path b c):
    weightOfEPsCF f (p.comp q)=weightOfEPsCF f p*weightOfEPsCF f q :=
  exact_weight_comp (fun {i j} _=>f i j) p q

end Mul

end Peanlib.QuiverWeightFinite
