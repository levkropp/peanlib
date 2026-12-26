import ListBoolCount
import Mathlib.Data.List.ReduceOption
namespace Peanlib.ListOptionShape
open Peanlib.ListBoolCount
theorem reduceFilter {α:Type u} (l:List (Option α)) : l.reduceOption.length=(l.filter Option.isSome).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases a with
    | none => exact ih
    | some a => exact congrArg Nat.succ ih
theorem complementFilter {α:Type u} (l:List (Option α)) :
    (l.filter Option.isNone).length=(l.filter (fun x=>!x.isSome)).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases a with
    | none => exact congrArg Nat.succ ih
    | some a => exact ih
theorem reduceCount {α:Type u} (l:List (Option α)) : l.reduceOption.length=l.countP Option.isSome :=
  (reduceFilter l).trans ((filterTally Option.isSome l).trans (countTally Option.isSome l).symm)
theorem optionPartition (cert:Cert) {α:Type u} (l:List (Option α)) :
    l.length=l.reduceOption.length+(l.filter Option.isNone).length :=
  (partition cert l Option.isSome).trans ((congrArg (fun z=>z+(l.filter (fun x=>!x.isSome)).length) (reduceFilter l).symm).trans (congrArg (Nat.add l.reduceOption.length) (complementFilter l).symm))
theorem reduceBound (cert:Cert) {α:Type u} (l:List (Option α)) : l.reduceOption.length≤l.length :=
  Eq.mp (congrArg (fun z=>z≤l.length) (reduceCount l).symm) (countBound cert Option.isSome l)
theorem reduceEq (cert:Cert) {α:Type u} (l:List (Option α)) :
    l.reduceOption.length=l.length ↔ ∀ a∈l,a.isSome := by
  rw [reduceCount]
  constructor
  · intro h a ha
    cases e:a.isSome with
    | true => rfl
    | false => exact False.elim (Nat.ne_of_lt ((ltLength cert l Option.isSome).mpr ⟨a,ha,e⟩) h)
  · exact fullEq cert Option.isSome l
theorem reduceLt (cert:Cert) {α:Type u} (l:List (Option α)) : l.reduceOption.length<l.length ↔ none∈l := by
  rw [reduceCount]
  constructor
  · intro h
    obtain ⟨a,ha,e⟩ := (ltLength cert l Option.isSome).mp h
    cases a with
    | none => exact ha
    | some a => exact False.elim (Bool.noConfusion e)
  · intro h
    exact (ltLength cert l Option.isSome).mpr ⟨none,h,rfl⟩
end Peanlib.ListOptionShape
#print axioms Peanlib.ListOptionShape.reduceFilter
#print axioms Peanlib.ListOptionShape.complementFilter
#print axioms Peanlib.ListOptionShape.reduceCount
#print axioms Peanlib.ListOptionShape.optionPartition
#print axioms Peanlib.ListOptionShape.reduceBound
#print axioms Peanlib.ListOptionShape.reduceEq
#print axioms Peanlib.ListOptionShape.reduceLt

