import KummerGraphBridgeBase
namespace Peanlib.CentralLowerGraphExact
open Peanlib.ScopeListSum Peanlib.KummerExact Peanlib.KummerGraphExact
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
abbrev CentralLowerLaw := NPair
  (∀ n x y:Nat, NLe 4 n → PGraph 4 n x → CGraph (2*n) n y → NLt x (n*y))
  (∀ n x y:Nat, NLt 0 n → PGraph 4 n x → CGraph (2*n) n y → NLe x (2*n*y))

theorem centralStrictGraph (claim:CentralLowerLaw) (n:Nat) (h:4≤n):
    Nat.pow 4 n<n*chooseNat (2*n) n := by
  apply Decidable.byContradiction; intro bad
  apply claim; intro strict _
  exact bad ((nLtIff _ _).mp (strict n (Nat.pow 4 n) (chooseNat (2*n) n) ((nLeIff _ _).mpr h) (powAt 4 n) (chooseGraph (2*n) n)))

theorem centralWeakGraph (claim:CentralLowerLaw) (n:Nat) (h:0<n):
    Nat.pow 4 n≤2*n*chooseNat (2*n) n := by
  apply Decidable.byContradiction; intro bad
  apply claim; intro _ weak
  exact bad ((nLeIff _ _).mp (weak n (Nat.pow 4 n) (chooseNat (2*n) n) ((nLtIff _ _).mpr h) (powAt 4 n) (chooseGraph (2*n) n)))
end Peanlib.CentralLowerGraphExact
#print axioms Peanlib.CentralLowerGraphExact.centralStrictGraph
#print axioms Peanlib.CentralLowerGraphExact.centralWeakGraph
