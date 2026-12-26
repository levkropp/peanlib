import Replay
import PellAddSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedPellRecurrence Peanlib.CheckedPellAdd Peanlib.Compare
theorem xn_add {a:Nat} (a1:1<a) (m n:Nat) : xnClean a a1 (m+n)=xnClean a a1 m*xnClean a a1 n+(a*a-1)*ynClean a a1 m*ynClean a a1 n := by
  have C : AddCert := by
    constructor
    · intro a d n no
      exact Replay.exportedNegative (fun f _=>f a d n no)
    · intro a d m x y hm n u v z w hn hmn no
      exact Replay.exportedNegative (fun _ f=>f a d m x y hm n u v z w hn hmn no)
  exact (addCF C a (a*a-1) m n).1
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.xn_add
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.xn_add
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.xn_add"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.xn_add
 unless ax.isEmpty do throwError "Axioms in Pell.xn_add: {ax}"
 logInfo "exact zero-axiom: Pell.xn_add"
