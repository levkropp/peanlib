import Replay
import PrimorialView
namespace Peanlib.PrimorialSmallExact
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.PrimorialView
theorem smallValues : cleanPrimorial 0=1 ∧ cleanPrimorial 1=1 ∧ cleanPrimorial 2=2 := by
  apply Stable.take; intro deny; apply Replay.exportedNegative
  intro app law
  apply tableExists app cleanPrimorial 1
  intro a ax; apply ax; intro b tf
  have h0 : Cell a b 0 1 := firstCell tf
  exact deny ((nAndIff Iff.rfl (nAndIff Iff.rfl Iff.rfl)).mp (law a b (cleanPrimorial 0) (cleanPrimorial 1) (cleanPrimorial 2) h0 (firstCell tf) (valueStep 0) (valueStep 1)))
theorem primZero : cleanPrimorial 0=1 := smallValues.1
theorem primOne : cleanPrimorial 1=1 := smallValues.2.1
theorem primTwo : cleanPrimorial 2=2 := smallValues.2.2
end Peanlib.PrimorialSmallExact
#print axioms Peanlib.PrimorialSmallExact.primZero
#print axioms Peanlib.PrimorialSmallExact.primOne
#print axioms Peanlib.PrimorialSmallExact.primTwo
