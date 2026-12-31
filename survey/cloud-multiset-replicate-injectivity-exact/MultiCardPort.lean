import WordPort
import Mathlib.Data.Multiset.Replicate
namespace Peanlib.CloudMultiCard
open Peanlib.CloudNatCastMapPrime
universe u
private theorem permLength {A:Type u} {l k:List A} (h:l.Perm k) : l.length=k.length := by
  induction h with
  | nil=>rfl
  | cons a p ih=>exact congrArg Nat.succ ih
  | swap a b l=>rfl
  | trans p q ih jq=>exact ih.trans jq
def cleanCard {A:Type u} (s:Multiset A):Nat :=
  Quot.liftOn s List.length (fun _ _ p=>permLength p)
private theorem repLength {A:Type u} (a:A) (n:Nat) : (List.replicate n a).length=n := by
  refine propagate (fun n=>(List.replicate n a).length=n) ?_ ?_ n
  · rfl
  · intro k ih;change (List.replicate k a).length+1=k+1
    exact congrArg Nat.succ ih
theorem repInjective {A:Type u} (a:A) : Function.Injective (Multiset.replicate · a) := by
  intro m n h
  have e:=congrArg cleanCard h
  change (List.replicate m a).length=(List.replicate n a).length at e
  rw [repLength,repLength] at e
  exact e
end Peanlib.CloudMultiCard
