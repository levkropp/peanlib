import QuadSupport
import Mathlib.NumberTheory.Pell
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedPell
open Peanlib.CheckedQuad
def Sol (d:Int) : Type := {a:Zsqrtd d // qmul (qstar a) a=qone d ∧ qmul a (qstar a)=qone d}
def sx {d:Int} (a:Sol d) : Int := a.val.re
def sy {d:Int} (a:Sol d) : Int := a.val.im
def px {d:Int} (a b:Sol d) : Int := (qmul a.val b.val).re
def py {d:Int} (a b:Sol d) : Int := (qmul a.val b.val).im
def ix {d:Int} (a:Sol d) : Int := (qstar a.val).re
def iy {d:Int} (a:Sol d) : Int := (qstar a.val).im
def nx {d:Int} (a:Sol d) : Int := (qneg a.val).re
def ny {d:Int} (a:Sol d) : Int := (qneg a.val).im
end Peanlib.CheckedPell
#print axioms Peanlib.CheckedPell.Sol
#print axioms Peanlib.CheckedPell.px
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.Solution₁
 let t ← getConstInfo ``Peanlib.CheckedPell.Sol
 let .defnInfo s := s | throwError "source definition missing"
 let .defnInfo t := t | throwError "normalized definition missing"
 let .ok true := Kernel.isDefEq (← getEnv) {} s.value t.value | throwError "Pell Solution subtype defeq failed"
 logInfo "Pell Solution subtype kernel defeq passed"
