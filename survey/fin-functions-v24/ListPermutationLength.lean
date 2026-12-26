import ListProductShape
import Mathlib.Data.List.Permutation
namespace Peanlib.ListPermutationLength
open Peanlib.FinCountClean
open Peanlib.ListUnitShape
open Peanlib.ListProductShape
abbrev Cert := Peanlib.FinSumClean.Cert
theorem auxShape {α:Type u} {β:Type v} (t:α) (ts ys:List α) (r:List β) (f:List α→β) :
    (List.permutationsAux2 t ts r ys f).2.length=r.length+tally unit ys.length := by
  induction ys generalizing f with
  | nil => rfl
  | cons a ys ih => exact congrArg Nat.succ (ih (fun x=>f (a::x)))
theorem auxLength (cert:Cert) {α:Type u} {β:Type v} (t:α) (ts ys:List α) (f:List α→β) :
    (List.permutationsAux2 t ts [] ys f).2.length=ys.length :=
  (auxShape t ts ys [] f).trans ((Nat.zero_add _).trans (unitIdentity cert _))
theorem primeShape {α:Type u} (s:List α) (x:α) : (List.permutations'Aux x s).length=tally unit (s.length+1) := by
  induction s with
  | nil => rfl
  | cons a s ih => exact congrArg Nat.succ ((mapLength _ _).trans ih)
theorem primeLength (cert:Cert) {α:Type u} (s:List α) (x:α) :
    (List.permutations'Aux x s).length=s.length+1 := (primeShape s x).trans (unitIdentity cert _)
theorem foldShape (cert:Cert) {α:Type u} (t:α) (ts:List α) (r L:List (List α)) (n:Nat)
    (h:∀ l∈L,l.length=n) :
    (L.foldr (fun y r=>(List.permutationsAux2 t ts r y id).2) r).length=r.length+tally (fun _=>n) L.length := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    change (List.permutationsAux2 t ts (L.foldr (fun y r=>(List.permutationsAux2 t ts r y id).2) r) a id).2.length=r.length+tally (fun _=>n) (L.length+1)
    rw [auxShape,unitIdentity cert,h a (.head _),ih (fun l hl=>h l (.tail _ hl))]
    exact Nat.add_assoc _ _ _
theorem foldLength (cert:Cert) {α:Type u} (t:α) (ts:List α) (r L:List (List α)) (n:Nat)
    (h:∀ l∈L,l.length=n) :
    (L.foldr (fun y r=>(List.permutationsAux2 t ts r y id).2) r).length=n*L.length+r.length :=
  (foldShape cert t ts r L n h).trans ((congrArg (Nat.add r.length) (constantTally cert n L.length)).trans
    ((Nat.add_comm _ _).trans (congrArg (fun z=>z+r.length) (Nat.mul_comm _ _))))
end Peanlib.ListPermutationLength
#print axioms Peanlib.ListPermutationLength.auxShape
#print axioms Peanlib.ListPermutationLength.auxLength
#print axioms Peanlib.ListPermutationLength.primeShape
#print axioms Peanlib.ListPermutationLength.primeLength
#print axioms Peanlib.ListPermutationLength.foldShape
#print axioms Peanlib.ListPermutationLength.foldLength
