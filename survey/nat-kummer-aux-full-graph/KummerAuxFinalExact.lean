import KummerAuxFullReplay
import KummerAuxGraphBase
namespace Peanlib.KummerAuxGraphExact
open Peanlib.LegendreExact Peanlib.KummerCarryExact Peanlib.KummerExact
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
theorem fullAuxLaw : AuxLaw := KummerAuxFullReplay.exportedNegative
theorem multiplicity_choose_aux {p n b k:Nat} (hp:cleanPrime p) (hkn:k≤n) :
    cleanIcoSum p n b =
      (cleanIcoSum p k b+cleanIcoSum p (n-k) b)+carryCount p k (n-k) b := by
  have e := readSubCF n k hkn
  have hp0:=Nat.lt_trans (Nat.succ_pos 0) (ValMulPA.MathlibView.lower p hp)
  exact (congrArg (fun m:Nat=>cleanIcoSum p m b) e.symm).trans (auxSumGraph fullAuxLaw p k (n-k) b hp0)
end Peanlib.KummerAuxGraphExact
#print axioms Peanlib.KummerAuxGraphExact.fullAuxLaw
#print axioms Peanlib.KummerAuxGraphExact.multiplicity_choose_aux
