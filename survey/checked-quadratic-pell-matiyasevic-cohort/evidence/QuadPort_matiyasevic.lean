import Replay
import PellMatiyasevicSupport
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
set_option maxRecDepth 4096
namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedPellRecurrence Peanlib.CheckedPellMatiyasevic Peanlib.Compare
theorem matiyasevic {a k x y:Nat} : MatLHS a k x y ↔ MatRHS a k x y := by
  have C : MatCert := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · intro a d n no
      exact Replay.exportedNegative (fun f _=>f a d n no)
    · intro a d x y hg no
      exact Replay.exportedNegative (fun _ T=>T (fun f _=>f a d x y hg no))
    · intro a d a1 n x y hg no
      exact Replay.exportedNegative (fun _ T=>T (fun _ U=>U (fun f _=>f a d a1 n x y hg no)))
    · intro u y a hu hy hc no
      exact Replay.exportedNegative (fun _ T=>T (fun _ U=>U (fun _ V=>V (fun f _=>f u y a hu hy hc no))))
    · intro a d k x y hx hy u v a1 prm kp hg hi ho no
      exact Replay.exportedNegative (fun _ T=>T (fun _ U=>U (fun _ V=>V (fun _ W=>W (fun f _=>f a d k x y hx hy u v a1 prm kp hg hi ho no)))))
    · intro a d k x y u b e s t b1 pa pb ha hb bm ba no
      exact Replay.exportedNegative (fun _ T=>T (fun _ U=>U (fun _ V=>V (fun _ W=>W (fun _ X=>X (fun f _=>f a d k x y u b e s t b1 pa pb ha hb bm ba no))))))
    · intro a d k x y u v b e s t a1 pa ky nxy nuv nst b1 pb bm ba vp yv sx tk no
      exact Replay.exportedNegative (fun _ T=>T (fun _ U=>U (fun _ V=>V (fun _ W=>W (fun _ X=>X (fun _ f=>f a d k x y u v b e s t a1 pa ky nxy nuv nst b1 pb bm ba vp yv sx tk no))))))
  exact fullCF C
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.matiyasevic
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.matiyasevic
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.matiyasevic"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.matiyasevic
 unless ax.isEmpty do throwError "Axioms in Pell.matiyasevic: {ax}"
 logInfo "exact zero-axiom: Pell.matiyasevic"
