import FinTableBase
import Mathlib.Data.List.Sublists
namespace Peanlib.ListChooseShape
open Peanlib.FinTableBase
abbrev FactorGraph (n y:Nat) := NEx fun a=>NEx fun b=>NPair (Cell a b 0 1)
  (NPair (∀ i x,NLt i n→Cell a b i x→Cell a b (i+1) ((i+1)*x)) (Cell a b n y))
abbrev ChooseGraph (n k z:Nat) := NPair (NLt n k→z=0) (NLe k n→NEx fun r=>NEx fun x=>NEx fun y=>NEx fun w=>
  NPair (k+r=n) (NPair (FactorGraph n x) (NPair (FactorGraph k y) (NPair (FactorGraph r w) (y*w*z=x)))))
abbrev FirstLaw := ∀ n,ChooseGraph n 0 1
abbrev EmptyLaw := ∀ n k,NLt n k→ChooseGraph n k 0
abbrev PascalLaw := ∀ n k x y,ChooseGraph n k x→ChooseGraph n (k+1) y→ChooseGraph (n+1) (k+1) (x+y)
abbrev UniqueLaw := ∀ n k x y,ChooseGraph n k x→ChooseGraph n k y→x=y
abbrev Cert := NPair FirstLaw (NPair EmptyLaw (NPair PascalLaw UniqueLaw))
theorem first (cert:Cert) : FirstLaw := fun n no=>cert (fun law _=>law n no)
theorem empty (cert:Cert) : EmptyLaw := fun n k h no=>cert (fun _ laws=>laws (fun law _=>law n k h no))
theorem pascal (cert:Cert) : PascalLaw := fun n k x y hx hy no=>cert (fun _ laws=>laws (fun _ laws=>laws (fun law _=>law n k x y hx hy no)))
theorem unique (cert:Cert) : UniqueLaw := fun n k x y hx hy=>Decidable.byContradiction fun no=>cert (fun _ laws=>laws (fun _ laws=>laws (fun _ law=>no (law n k x y hx hy))))
def scalar {α:Type u} : List α→Nat→Nat
  | [],0 => 1
  | [],_+1 => 0
  | _::_,0 => 1
  | _::l,k+1 => scalar l k+scalar l (k+1)
theorem scalarGraph (cert:Cert) {α:Type u} (l:List α) (k:Nat) : ChooseGraph l.length k (scalar l k) := by
  induction l generalizing k with
  | nil =>
    cases k with
    | zero => exact first cert 0
    | succ k => exact empty cert 0 (k+1) ((nLtIff _ _).mpr (Nat.succ_pos k))
  | cons a l ih =>
    cases k with
    | zero => exact first cert (l.length+1)
    | succ k => exact pascal cert l.length k _ _ (ih k) (ih (k+1))
theorem nativeGraph (cert:Cert) (n k:Nat) : ChooseGraph n k (Nat.choose n k) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => exact first cert 0
    | succ k => exact empty cert 0 (k+1) ((nLtIff _ _).mpr (Nat.succ_pos k))
  | succ n ih =>
    cases k with
    | zero => exact first cert (n+1)
    | succ k => exact pascal cert n k _ _ (ih k) (ih (k+1))
theorem auxShape {α:Type u} {β:Type v} (l:List α) (k:Nat) (f:List α→β) (r:List β) :
    (List.sublistsLenAux k l f r).length=r.length+scalar l k := by
  induction l generalizing k f r with
  | nil => cases k <;> rfl
  | cons a l ih =>
    cases k with
    | zero => rfl
    | succ k =>
      change (List.sublistsLenAux (k+1) l f (List.sublistsLenAux k l (fun t=>f (a::t)) r)).length=r.length+(scalar l k+scalar l (k+1))
      rw [ih (k+1),ih k]
      exact Nat.add_assoc _ _ _
theorem lenShape {α:Type u} (l:List α) (k:Nat) : (List.sublistsLen k l).length=scalar l k :=
  (auxShape l k id []).trans (Nat.zero_add _)
theorem sublistsLenLength (cert:Cert) {α:Type u} (l:List α) (k:Nat) : (List.sublistsLen k l).length=Nat.choose l.length k :=
  (lenShape l k).trans (unique cert l.length k _ _ (scalarGraph cert l k) (nativeGraph cert l.length k))
end Peanlib.ListChooseShape
#print axioms Peanlib.ListChooseShape.first
#print axioms Peanlib.ListChooseShape.empty
#print axioms Peanlib.ListChooseShape.pascal
#print axioms Peanlib.ListChooseShape.unique
#print axioms Peanlib.ListChooseShape.scalarGraph
#print axioms Peanlib.ListChooseShape.nativeGraph
#print axioms Peanlib.ListChooseShape.auxShape
#print axioms Peanlib.ListChooseShape.lenShape
#print axioms Peanlib.ListChooseShape.sublistsLenLength
