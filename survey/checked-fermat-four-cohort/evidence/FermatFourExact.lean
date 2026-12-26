import Arithmetic
import FermatFourSupport
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
namespace Peanlib.FermatFour
theorem signedNo42 {a b c : Int} (ha : a≠0) (hb : b≠0) :
    Int.add (Int.pow a 4) (Int.pow b 4) ≠ Int.pow c 2 := by
  intro h
  exact Replay.arithmetic.1 a.natAbs b.natAbs c.natAbs (absNonzero a ha) (absNonzero b hb) (signedEqTranslate a b c h)
theorem natNo44 : ∀ a b c : Nat, a≠0 → b≠0 → c≠0 →
    Nat.pow a 4 + Nat.pow b 4 ≠ Nat.pow c 4 := by
  intro a b c ha hb _ h
  let l : Nat.pow a 4+Nat.pow b 4=nq a+nq b :=
    (congrArg (·+Nat.pow b 4) (natFourth a)).trans (congrArg (nq a+·) (natFourth b))
  exact Replay.arithmetic.2 a b c ha hb (l.symm.trans (h.trans (natFourth c)))
end Peanlib.FermatFour
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  for (source,proof) in [(`not_fermat_42,`Peanlib.FermatFour.signedNo42),(`fermatLastTheoremFour,`Peanlib.FermatFour.natNo44)] do
    let o ← getConstInfo source
    let p ← getConstInfo proof
    let .ok true := Kernel.isDefEq env {} o.type p.type | throwError "type mismatch {source}"
    let ax ← collectAxioms proof
    unless ax.isEmpty do throwError "axioms {proof}: {ax}"
    logInfo m!"normalized exact zero-axiom {source} <- {proof}"
