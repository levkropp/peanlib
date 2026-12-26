import FibRatSupport
namespace Peanlib.IntFibRecPort
open Peanlib.IntFib Peanlib.IntFibRec Peanlib.SignedEncoding Peanlib.SignedBits Peanlib.SignedCongr Peanlib.SignedDiv Peanlib.IntXgcd Peanlib.ZModInt Peanlib.Compare Peanlib.IntUnit Peanlib.SignedMagnitude
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
theorem coeFibNegExact : ∀ (n : Int), rint (iFib (-n)) = mulIntRat (negOneZPowRat (n+1)) (iFib n) (negOneZPowDen (n+1)) := by
  intro n
  rw [mulIntRatValue]
  apply congrArg rint
  have e := signedNegCF IntFibReplay_fib_total.exportedNegative n
  unfold negCFIte at e
  cases cleanDecEven n with
  | isTrue h=>
    have hn : ¬ Even (n+1) := fun h' => ((evenNextCF n).mp h') h
    have p := congrArg Rat.num (negOneZPowOdd (n+1) hn)
    rw [if_pos h] at e
    rw [p]
    change iFib (-n)=(-1:Int)*iFib n
    exact e.trans (((intMulCommXCF (-1) (iFib n)).trans (intMulNegOneCF _)).symm)
  | isFalse h=>
    have hn : Even (n+1) := (evenNextCF n).mpr h
    have p := congrArg Rat.num (negOneZPowEven (n+1) hn)
    rw [if_neg h] at e
    rw [p]
    change iFib (-n)=(1:Int)*iFib n
    exact e.trans (((intMulCommXCF 1 (iFib n)).trans (intMulOneCF _)).symm)
end Peanlib.IntFibRecPort
#print axioms Peanlib.IntFibRecPort.coeFibNegExact
