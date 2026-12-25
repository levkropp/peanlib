import GraphSupport
import Arithmetic
import Mathlib.Data.Fin.Basic
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
theorem exact_41629b4d7693 : type_of% @Fin.val_sub_one_of_ne_zero := by
  intro x0 x1 x2
  have certificate := Replay.arithmetic x0 x1.val ((0:Nat) % (x0)) ((1:Nat) % (x0)) ((x0) - ((1:Nat) % (x0))) ((((x0) - ((1:Nat) % (x0))) + (x1.val)) % (x0)) ((x1.val) - (1:Nat)) ((0:Nat) - (x0)) ((1:Nat) - (x0)) ((((x0) - ((1:Nat) % (x0))) + (x1.val)) - (x0)) (Peanlib.SubgraphSupport.modGraph (0:Nat) (x0)) (Peanlib.SubgraphSupport.modGraph (1:Nat) (x0)) (Peanlib.SubgraphSupport.subGraph (x0) ((1:Nat) % (x0))) (Peanlib.SubgraphSupport.modGraph (((x0) - ((1:Nat) % (x0))) + (x1.val)) (x0)) (Peanlib.SubgraphSupport.subGraph (x1.val) (1:Nat)) (Peanlib.SubgraphSupport.subGraph (0:Nat) (x0)) (Peanlib.SubgraphSupport.subGraph (1:Nat) (x0)) (Peanlib.SubgraphSupport.subGraph (((x0) - ((1:Nat) % (x0))) + (x1.val)) (x0)) ( x1.isLt ) (fun h0 => ( x2 ) (Fin.eq_of_val_eq ( h0 )))
  exact ( certificate )
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_41629b4d7693
