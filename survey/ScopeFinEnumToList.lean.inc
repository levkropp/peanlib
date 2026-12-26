namespace Peanlib.FinEnumToList
open Peanlib.ScopeListSum
universe u
def toListCF (α:Type u) [e:FinEnum α] : List α := (List.finRange e.card).map e.equiv.invFun
theorem memToListPA (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) {α:Type u} [e:FinEnum α] (x:α) : x∈toListCF α := by
  change x∈(List.finRange e.card).map e.equiv.invFun
  rw [←finRangeOfFnMapPA shift unshift zero e.card e.equiv.invFun]
  let i:=e.equiv.toFun x
  have h:i.val<(List.ofFn e.equiv.invFun).length:=Eq.mp (congrArg (fun n=>i.val<n) (ofFnLenCF e.card e.equiv.invFun).symm) i.isLt
  have eq:(List.ofFn e.equiv.invFun).get ⟨i.val,h⟩=x:=(ofFnGetPA unshift e.card e.equiv.invFun i.val h i.isLt).trans (e.equiv.left_inv x)
  exact eq ▸ basicGetMemPA unshift _ ⟨i.val,h⟩
theorem nodupToListPA (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) {α:Type u} [e:FinEnum α] : (toListCF α).Nodup := by
  change ((List.finRange e.card).map e.equiv.invFun).Nodup
  rw [←finRangeOfFnMapPA shift unshift zero e.card e.equiv.invFun]
  exact (finRangeOfFnNodupPA shift unshift zero e.card e.equiv.invFun).mpr (fun {i j} h=>(e.equiv.right_inv i).symm.trans ((congrArg e.equiv.toFun h).trans (e.equiv.right_inv j)))
end Peanlib.FinEnumToList
