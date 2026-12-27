import ListGetDSupport
import Mathlib.Data.List.ToFinsupp
namespace Peanlib.CloudListFinsupp
open Peanlib.ScopeListSum
universe u
set_option linter.unusedVariables false
theorem applyLt : ∀ {M:Type u} [Zero M] (l:List M)
    [DecidablePred (fun i=>cleanGetD l i 0≠0)] (n:Nat) (h:n<l.length),
    cleanGetD l n 0=l.get ⟨n,h⟩ := by
  intro M z l pred n h
  exact getDReadPA lookupUnshift l 0 n h
theorem applyFin : ∀ {M:Type u} [Zero M] (l:List M)
    [DecidablePred (fun i=>cleanGetD l i 0≠0)] (n:Fin l.length),
    cleanGetD l n.val 0=l.get n := by
  intro M z l pred n
  exact getDReadPA lookupUnshift l 0 n.val n.isLt
theorem applyLe : ∀ {M:Type u} [Zero M] (l:List M)
    [DecidablePred (fun i=>cleanGetD l i 0≠0)] (n:Nat),
    l.length≤n→cleanGetD l n 0=0 := by
  intro M z l pred n h
  exact getDDefaultPA lookupLEUnshift l 0 n h
end Peanlib.CloudListFinsupp
#print axioms Peanlib.CloudListFinsupp.applyLt
#print axioms Peanlib.CloudListFinsupp.applyFin
#print axioms Peanlib.CloudListFinsupp.applyLe
