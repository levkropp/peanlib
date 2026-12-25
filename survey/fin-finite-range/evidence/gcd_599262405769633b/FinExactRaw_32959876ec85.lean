import GraphSupport
import Arithmetic
import Mathlib.Data.Fin.Rev
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
theorem exact_32959876ec85 : type_of% @Fin.rev_bijective := by
  intro x0
  have certificate := Replay.arithmetic x0
  exact by have invol : ∀ x1 : Fin x0, x1.rev.rev = x1 := fun x1 => Fin.eq_of_val_eq (certificate x1.val ((x0) - ((x1.val) + (1:Nat))) ((x0) - (((x0) - ((x1.val) + (1:Nat))) + (1:Nat))) (Peanlib.SubgraphSupport.subGraph (x0) ((x1.val) + (1:Nat))) (Peanlib.SubgraphSupport.subGraph (x0) (((x0) - ((x1.val) + (1:Nat))) + (1:Nat))) ( x1.isLt )); exact ⟨fun x y h => (invol x).symm.trans ((congrArg Fin.rev h).trans (invol y)),fun x => ⟨x.rev,invol x⟩⟩
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_32959876ec85
