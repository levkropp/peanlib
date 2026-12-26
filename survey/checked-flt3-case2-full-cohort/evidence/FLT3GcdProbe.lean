import Mathlib.NumberTheory.FLT.Three
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
namespace Peanlib.FLT3GcdProbe
def rg (a b c:Int):Int := Finset.gcd {a,b,c} id
def gc (a b:Int):Int := Int.ofNat (Int.gcd a b)
def fg (a b c:Int):Int := gc a (gc b c)
def bg (a b c:Int):Int := if b=c then (if a=c then Int.ofNat c.natAbs else gc a (Int.ofNat c.natAbs)) else (if a=b∨a=c then gc b (Int.ofNat c.natAbs) else gc a (gc b (Int.ofNat c.natAbs)))
def rawProp (a b c:Int):Prop := Finset.gcd {a,b,c} id=1
def cleanProp (a b c:Int):Prop := fg a b c=1
def cleanBranchProp (a b c:Int):Prop := bg a b c=1
end Peanlib.FLT3GcdProbe
open Lean Meta Elab Command Peanlib.FLT3GcdProbe in
run_cmd liftTermElabM do
  let env ← getEnv
  for (a,b) in #[ (`rg,`fg),(`rg,`bg),(`rawProp,`cleanProp),(`rawProp,`cleanBranchProp)] do
    let a:=`Peanlib.FLT3GcdProbe ++ a
    let b:=`Peanlib.FLT3GcdProbe ++ b
    let .ok k:=Kernel.isDefEq env {} (mkConst a) (mkConst b) | throwError "kernel error"
    logInfo m!"{a} {b}: {k}; axiom clean: {← collectAxioms b}"
