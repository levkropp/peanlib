import KummerFullReplay
import KummerGraphBridgeBase
namespace Peanlib.KummerGraphExact
open Peanlib.LegendreExact Peanlib.FactorialFactorizationExact Peanlib.KummerCarryExact Peanlib.KummerExact
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384

theorem fullGraph : GraphLaw := KummerFullReplay.exportedNegative

theorem factorization_choose' {p n k b:Nat} (hp:cleanPrime p) (hnb:DigitLenPA.Compare.floorLog p (n+k)<b) :
    scalarFactor (chooseNat (n+k) k) p=carryCount p k n b :=
  (scalarFactorEq _ _ hp).trans (valChooseGraph fullGraph p n k b hp hnb)

theorem factorization_choose {p n k b:Nat} (hp:cleanPrime p) (hkn:k≤n) (hnb:DigitLenPA.Compare.floorLog p n<b) :
    scalarFactor (chooseNat n k) p=carryCount p k (n-k) b := by
  have e:(n-k)+k=n:=(Nat.add_comm _ _).trans (readSubCF n k hkn)
  have bound:DigitLenPA.Compare.floorLog p ((n-k)+k)<b :=
    Eq.mp (congrArg (fun t:Nat=>DigitLenPA.Compare.floorLog p t<b) e.symm) hnb
  exact (congrArg (fun t:Nat=>scalarFactor (chooseNat t k) p) e.symm).trans
    (Peanlib.KummerGraphExact.factorization_choose' (n:=n-k) hp bound)
end Peanlib.KummerGraphExact
#print axioms Peanlib.KummerGraphExact.fullGraph
#print axioms Peanlib.KummerGraphExact.factorization_choose'
#print axioms Peanlib.KummerGraphExact.factorization_choose
