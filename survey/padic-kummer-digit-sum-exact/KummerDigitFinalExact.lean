import KummerDigitReplay
import KummerDigitGraphBase
import Mathlib.NumberTheory.Padics.PadicVal.Basic
namespace Peanlib.KummerDigitGraphExact
open Peanlib.ScopeListSum Peanlib.LegendreExact Peanlib.KummerExact
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384

theorem fullDigitLaw : DigitLaw := KummerDigitReplay.exportedNegative

theorem sub_one_mul_padicValNat_choose_eq_sub_sum_digits' {p k n:Nat} [hp:Fact (cleanPrime p)] :
    (p-1)*cleanVal p (chooseNat (n+k) k) =
      sumNat (cleanDigits p k)+sumNat (cleanDigits p n)-sumNat (cleanDigits p (n+k)) :=
  digitChooseGraph fullDigitLaw p n k hp.out

theorem sub_one_mul_padicValNat_choose_eq_sub_sum_digits {p k n:Nat} [hp:Fact (cleanPrime p)] (h:k≤n) :
    (p-1)*cleanVal p (chooseNat n k) =
      sumNat (cleanDigits p k)+sumNat (cleanDigits p (n-k))-sumNat (cleanDigits p n) := by
  have e:(n-k)+k=n:=(Nat.add_comm _ _).trans (readSubCF n k h)
  exact (congrArg (fun t:Nat=>(p-1)*cleanVal p (chooseNat t k)) e.symm).trans
    ((sub_one_mul_padicValNat_choose_eq_sub_sum_digits' (p:=p) (n:=n-k) (k:=k)).trans
      (congrArg (fun t:Nat=>sumNat (cleanDigits p k)+sumNat (cleanDigits p (n-k))-sumNat (cleanDigits p t)) e))
end Peanlib.KummerDigitGraphExact
#print axioms Peanlib.KummerDigitGraphExact.fullDigitLaw
#print axioms Peanlib.KummerDigitGraphExact.sub_one_mul_padicValNat_choose_eq_sub_sum_digits'
#print axioms Peanlib.KummerDigitGraphExact.sub_one_mul_padicValNat_choose_eq_sub_sum_digits
