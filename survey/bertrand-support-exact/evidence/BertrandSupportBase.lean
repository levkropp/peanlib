import FactorizationRangeGraphBase
namespace Peanlib.BertrandSupportExact
open Peanlib.ScopeListSum Peanlib.LegendreExact Peanlib.KummerExact Peanlib.KummerGraphExact Peanlib.FactorizationRangeGraphExact
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
abbrev NoPrimeGraph (n:Nat) := ∀ p:Nat, NPr p → NLt n p → NLt (2*n) p
abbrev SupportLaw := ∀ n q x z:Nat, NLt 2 n → NoPrimeGraph n → QGraphPA (2*n) 3 q →
  CGraph (2*n) n x → RangeGraph x (q+1) z → x=z
theorem smallGraph (claim:SupportLaw) (n:Nat) (hn:2<n)
    (no : ∀ p:Nat, cleanPrime p → n<p → 2*n<p) :
    chooseNat (2*n) n = fullRangeProd (chooseNat (2*n) n) (2*n/3+1) := by
  have np : NoPrimeGraph n := fun p hp hl =>
    (nLtIff _ _).mpr (no p (cleanPrimeFromGraph p hp) ((nLtIff _ _).mp hl))
  exact (claim n (2*n/3) (chooseNat (2*n) n) (rangeScan (chooseNat (2*n) n) (2*n/3+1))
    ((nLtIff _ _).mpr hn) np (quotGraphPA _ _) (chooseGraph _ _) (rangeGraphTotal _ _)).trans (rangeScanEq _ _)
end Peanlib.BertrandSupportExact
#print axioms Peanlib.BertrandSupportExact.smallGraph
