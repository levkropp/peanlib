import Mathlib.NumberTheory.Bernoulli
import RatCFPriorArithmetic
import NNRatAdditionSupport
import NNRatDivisionSupport
import Lean.Util.CollectAxioms
namespace Peanlib.BernoulliMirror
open Peanlib.RatCoreBridge Peanlib.RatAdditionBridge Peanlib.RatProductBridge Peanlib.RatDivisionBridge
open Finset
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
abbrev ac : AddCert := RatCFPriorReplay.arithmetic.1
abbrev pc : ProductCert := RatCFPriorReplay.arithmetic.2.1.1
def rawFin (n:Nat) (f:Fin n→Rat):Rat := ∑ k, f k
def cleanFin (n:Nat) (f:Fin n→Rat):Rat :=
  ((List.finRange n).map f).foldr (radd ac) rzero
def rawRange (n:Nat) (f:Nat→Rat):Rat := ∑ k ∈ range n, f k
def cleanRange (n:Nat) (f:Nat→Rat):Rat :=
  ((List.range n).map f).foldr (radd ac) rzero
def cleanCoeff (n k:Nat):Rat :=
  rdiv pc (rnat (Nat.choose n k)) (radd ac (rsub ac (rnat n) (rnat k)) rone)
def rawCoeff (n k:Nat):Rat :=
  (n.choose k : Rat) / ((n:Rat)-(k:Rat)+1)
def cleanBern : Nat→Rat :=
  WellFounded.Nat.fix (fun x:Nat=>x) fun n rec =>
    rsub ac rone (cleanFin n fun k=>rmul pc (cleanCoeff n k) (rec k.val k.isLt))
end Peanlib.BernoulliMirror
open Lean Meta Elab Command
run_cmd liftTermElabM do
 let env ← getEnv
 for (a,b) in #[ (`Peanlib.BernoulliMirror.rawFin,`Peanlib.BernoulliMirror.cleanFin),
                  (`Peanlib.BernoulliMirror.rawRange,`Peanlib.BernoulliMirror.cleanRange),
                  (`Peanlib.BernoulliMirror.rawCoeff,`Peanlib.BernoulliMirror.cleanCoeff),
                  (`bernoulli',`Peanlib.BernoulliMirror.cleanBern)] do
  let some (.defnInfo da) := env.find? a | throwError "raw not def {a}"
  let some (.defnInfo db) := env.find? b | throwError "clean not def {b}"
  let .ok ok := Kernel.isDefEq env {} da.value db.value | throwError "kernel check failed {a}"
  logInfo m!"DEF {a} / {b}: {ok}"
#print axioms Peanlib.BernoulliMirror.cleanFin
#print axioms Peanlib.BernoulliMirror.cleanRange
#print axioms Peanlib.BernoulliMirror.cleanCoeff
#print axioms Peanlib.BernoulliMirror.cleanBern
