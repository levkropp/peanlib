import Replay
import PellPowerDiophantineSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedPellRecurrence Peanlib.CheckedPellPowerDiophantine Peanlib.Compare
theorem eq_pow_of_pell {m b k:Nat} : Nat.pow b k=m ↔ FullRHS m b k := by
  have C : DiophantineCert := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro a d n no
      exact Replay.exportedNegative (fun f _=>f a d n no)
    · intro b n no
      exact Replay.exportedNegative (fun _ t=>t (fun f _=>f b n no))
    · intro b k w d a y p hb hk bw kw prm hg hp no
      exact Replay.exportedNegative (fun _ t=>t (fun _ u=>u (fun f _=>f b k w d a y p hb hk bw kw prm hg hp no)))
    · intro a d b k x y p t c prm hg hp ceq teq no
      exact Replay.exportedNegative (fun _ T=>T (fun _ U=>U (fun _ W=>W (fun f _=>f a d b k x y p t c prm hg hp ceq teq no))))
    · intro b k w d z a da t c x y m p hb hk bw kw prm norm a1 pa sub teq mt hg hm hp
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ T=>T (fun _ U=>U (fun _ W=>W (fun _ f=>no (f b k w d z a da t c x y m p hb hk bw kw prm norm a1 pa sub teq mt hg hm hp)))))
  exact fullCF C
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.eq_pow_of_pell
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.eq_pow_of_pell
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.eq_pow_of_pell"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.eq_pow_of_pell
 unless ax.isEmpty do throwError "Axioms in Pell.eq_pow_of_pell: {ax}"
 logInfo "exact zero-axiom: Pell.eq_pow_of_pell"
