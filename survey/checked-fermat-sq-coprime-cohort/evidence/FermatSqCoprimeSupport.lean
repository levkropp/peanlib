import Fermat42AuxSupport
import IntPrimeSupport
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
namespace Peanlib.FermatSqCoprime
open Peanlib.FermatFour Peanlib.Fermat42Aux Peanlib.SignedMagnitude
abbrev ss (a b:Int) := Int.add (Int.pow a 2) (Int.pow b 2)
theorem ssMagnitude (a b:Int) : (ss a b).natAbs=a.natAbs*a.natAbs+b.natAbs*b.natAbs := by
  have E : ss a b=Int.ofNat (a.natAbs*a.natAbs+b.natAbs*b.natAbs) :=
    (congrArg (fun x=>Int.add x (Int.pow b 2)) (intSquare a)).trans (congrArg (Int.add (Int.ofNat (nsq a.natAbs))) (intSquare b))
  exact congrArg Int.natAbs E
end Peanlib.FermatSqCoprime
#print axioms Peanlib.FermatSqCoprime.ssMagnitude
