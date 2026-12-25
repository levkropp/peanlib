import GraphSupport
import Arithmetic
import Mathlib.Algebra.Group.Fin.Basic
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
theorem exact_08625a5f96f4 : ∀ {_x0 : Nat} {_x1 : Fin (Nat.succ _x0)}, ((((((Nat.succ _x0) - ((1:Nat) % (Nat.succ _x0))) + _x1.val) % (Nat.succ _x0)) < _x1.val) ↔ (((0:Nat) % (Nat.succ _x0)) < _x1.val)) := by
  intro x0 x1
  have certificate := Replay.arithmetic x0 x1.val ((1:Nat) % ((x0) + (1:Nat))) (((x0) + (1:Nat)) - ((1:Nat) % ((x0) + (1:Nat)))) (((((x0) + (1:Nat)) - ((1:Nat) % ((x0) + (1:Nat)))) + (x1.val)) % ((x0) + (1:Nat))) ((0:Nat) % ((x0) + (1:Nat))) ((1:Nat) - ((x0) + (1:Nat))) (((((x0) + (1:Nat)) - ((1:Nat) % ((x0) + (1:Nat)))) + (x1.val)) - ((x0) + (1:Nat))) ((0:Nat) - ((x0) + (1:Nat))) (Peanlib.SubgraphSupport.modGraph (1:Nat) ((x0) + (1:Nat))) (Peanlib.SubgraphSupport.subGraph ((x0) + (1:Nat)) ((1:Nat) % ((x0) + (1:Nat)))) (Peanlib.SubgraphSupport.modGraph ((((x0) + (1:Nat)) - ((1:Nat) % ((x0) + (1:Nat)))) + (x1.val)) ((x0) + (1:Nat))) (Peanlib.SubgraphSupport.modGraph (0:Nat) ((x0) + (1:Nat))) (Peanlib.SubgraphSupport.subGraph (1:Nat) ((x0) + (1:Nat))) (Peanlib.SubgraphSupport.subGraph ((((x0) + (1:Nat)) - ((1:Nat) % ((x0) + (1:Nat)))) + (x1.val)) ((x0) + (1:Nat))) (Peanlib.SubgraphSupport.subGraph (0:Nat) ((x0) + (1:Nat))) ( x1.isLt )
  exact (Iff.intro (fun h0 => ( ( certificate ).mp ( h0 ) )) (fun h0 => ( ( certificate ).mpr ( h0 ) )))
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_08625a5f96f4
