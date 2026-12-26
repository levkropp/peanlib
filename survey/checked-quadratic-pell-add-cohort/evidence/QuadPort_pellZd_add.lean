import Replay
import PellAddSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedPellRecurrence Peanlib.CheckedPellAdd Peanlib.Compare
theorem pellZd_add {a:Nat} (a1:1<a) (m n:Nat) : pellZdClean a a1 (m+n)=pMul (pellZdClean a a1 m) (pellZdClean a a1 n) := by
  have C : AddCert := by
    constructor
    · intro a d n no
      exact Replay.exportedNegative (fun f _=>f a d n no)
    · intro a d m x y hm n u v z w hn hmn no
      exact Replay.exportedNegative (fun _ f=>f a d m x y hm n u v z w hn hmn no)
  have H := addCF C a (a*a-1) m n
  exact congrArg₂ (fun x y:Nat=>(⟨Int.ofNat x,Int.ofNat y⟩:Zsqrtd (Int.ofNat (a*a-1)))) H.1 H.2
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.pellZd_add
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.pellZd_add
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.pellZd_add"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.pellZd_add
 unless ax.isEmpty do throwError "Axioms in Pell.pellZd_add: {ax}"
 logInfo "exact zero-axiom: Pell.pellZd_add"
