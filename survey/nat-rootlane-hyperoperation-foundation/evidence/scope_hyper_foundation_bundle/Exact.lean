import FoundationNative
namespace Peanlib.HyperExact
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.HyperView Peanlib.HyperTraceView
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
theorem zero (m k:Nat) : cleanHyper 0 m k=k+1 := by
  apply Stable.take; intro deny; apply Peanlib.HyperFoundationNative.foundation
  intro total rest; apply rest; intro unique rest; apply rest; intro b0 rest; apply rest; intro b1 rest; apply rest; intro b2 rest; apply rest; intro b3 rest; apply rest; intro rec rest; apply rest; intro inv rest; apply rest; intro v0 other
  exact deny (v0 m k _ (witnessGiven b0 b1 b2 b3 rec m 0 k))
theorem largeZero (n m:Nat) : cleanHyper (n+3) m 0=1 := by
  apply Stable.take; intro deny; apply Peanlib.HyperFoundationNative.foundation
  intro total rest; apply rest; intro unique rest; apply rest; intro b0 rest; apply rest; intro b1 rest; apply rest; intro b2 rest; apply rest; intro b3 rest; apply rest; intro rec rest; apply rest; intro inv rest; apply rest; intro v0 rest; apply rest; intro v1 rest; apply rest; intro v2 v3
  exact deny (v3 m n _ (witnessGiven b0 b1 b2 b3 rec m (n+3) 0))
theorem recursion (n m k:Nat) : cleanHyper (n+1) m (k+1)=cleanHyper n m (cleanHyper (n+1) m k) := by
  apply Stable.take; intro deny; apply Peanlib.HyperFoundationNative.foundation
  intro total rest; apply rest; intro unique rest; apply rest; intro b0 rest; apply rest; intro b1 rest; apply rest; intro b2 rest; apply rest; intro b3 rest; apply rest; intro rec other
  have g := witnessGiven b0 b1 b2 b3 rec
  exact deny (unique m (n+1) (k+1) _ _ (g m (n+1) (k+1)) (rec m n k (cleanHyper (n+1) m k) (cleanHyper n m (cleanHyper (n+1) m k)) (g m (n+1) k) (g m n (cleanHyper (n+1) m k))))
end Peanlib.HyperExact
#print axioms Peanlib.HyperExact.zero
#print axioms Peanlib.HyperExact.largeZero
#print axioms Peanlib.HyperExact.recursion
