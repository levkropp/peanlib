import KummerFinalExact
import Mathlib.NumberTheory.Padics.PadicVal.Basic
namespace Peanlib.PadicKummerExact
open Peanlib.LegendreExact Peanlib.KummerCarryExact Peanlib.KummerExact Peanlib.KummerGraphExact
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384

theorem padicValNat_choose' {p n k b:Nat} [hp:Fact (cleanPrime p)] (hnb:DigitLenPA.Compare.floorLog p (n+k)<b) :
    cleanVal p (chooseNat (n+k) k)=carryCount p k n b :=
  valChooseGraph fullGraph p n k b hp.out hnb

theorem padicValNat_choose {p n k b:Nat} [hp:Fact (cleanPrime p)] (hkn:k≤n) (hnb:DigitLenPA.Compare.floorLog p n<b) :
    cleanVal p (chooseNat n k)=carryCount p k (n-k) b := by
  have e:(n-k)+k=n:=(Nat.add_comm _ _).trans (readSubCF n k hkn)
  have bound:DigitLenPA.Compare.floorLog p ((n-k)+k)<b :=
    Eq.mp (congrArg (fun t:Nat=>DigitLenPA.Compare.floorLog p t<b) e.symm) hnb
  exact (congrArg (fun t:Nat=>cleanVal p (chooseNat t k)) e.symm).trans
    (padicValNat_choose' (n:=n-k) bound)
end Peanlib.PadicKummerExact
#print axioms Peanlib.PadicKummerExact.padicValNat_choose'
#print axioms Peanlib.PadicKummerExact.padicValNat_choose
