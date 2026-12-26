import ExactFibAdd
import IntFibRecPort_fib_dvd
import Lean.Util.CollectAxioms
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
namespace Peanlib.FibPrivateExact
open Peanlib.IntFib Peanlib.IntFibRecPort
theorem natCastAdd : ∀ (m : Nat) (n : Int), iFib ((m:Int)+n) = iFib ((m:Int)-1)*iFib n + iFib (m:Int)*iFib (n+1) :=
  fun m n=>fibAddExact (m:Int) n
theorem addNatCast : ∀ (m : Int) (n : Nat), iFib (m+(n:Int)) = iFib (m-1)*iFib (n:Int)+iFib m*iFib ((n:Int)+1) :=
  fun m n=>fibAddExact m (n:Int)
theorem negNatCastAddNegNatCast : ∀ (m n : Nat), iFib (-(m:Int)+ -(n:Int)) = iFib (-(m:Int)-1)*iFib (-(n:Int))+iFib (-(m:Int))*iFib (-(n:Int)+1) :=
  fun m n=>fibAddExact (-(m:Int)) (-(n:Int))
theorem natCastDvd {m : Nat} {n : Int} (h : (m:Int)∣n) : iFib (m:Int)∣iFib n :=
  Peanlib.IntFibRecPort.fib_dvd m n h
end Peanlib.FibPrivateExact
#print axioms Peanlib.FibPrivateExact.natCastAdd
#print axioms Peanlib.FibPrivateExact.addNatCast
#print axioms Peanlib.FibPrivateExact.negNatCastAddNegNatCast
#print axioms Peanlib.FibPrivateExact.natCastDvd
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  for (short,p) in [("fib_natCast_add",``Peanlib.FibPrivateExact.natCastAdd),("fib_add_natCast",``Peanlib.FibPrivateExact.addNatCast),("fib_neg_natCast_add_neg_natCast",``Peanlib.FibPrivateExact.negNatCastAddNegNatCast),("fib_natCast_dvd",``Peanlib.FibPrivateExact.natCastDvd)] do
    let src := Name.str (Name.str (Name.num `_private.Mathlib.Data.Int.Fib.Basic 0) "Int") short
    let a ← getConstInfo src
    let b ← getConstInfo p
    let .ok true := Kernel.isDefEq (← getEnv) {} a.type b.type | throwError "actual source mismatch {src}: {a.type} vs {b.type}"
    unless (← collectAxioms p).isEmpty do throwError "saved theorem has axioms"
    logInfo "exact zero-axiom: {src}"
