import FermatSqCoprimeReplay
import FermatSqCoprimeSupport
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
namespace Peanlib.FermatSqCoprime
open Peanlib.FermatFour Peanlib.Fermat42Aux Peanlib.SignedMagnitude
theorem natLeft (r s:Nat) (h:GC s r) : GC (r*r+s*s) r := by
  intro d h1 h2
  exact Peanlib.Compare.Stable.take (fun bad=>FermatSqCoprimeReplay.exportedNegative r s (fun f _=>bad (f h d h1 h2)))
theorem natProduct (r s:Nat) (h:GC r s) : GC (r*r+s*s) (r*s) := by
  intro d h1 h2
  exact Peanlib.Compare.Stable.take (fun bad=>FermatSqCoprimeReplay.exportedNegative r s (fun _ f=>bad (f h d h1 h2)))
theorem exactLeft {r s:Int} (h:RC s r) : RC (ss r s) r := by
  apply (coGraph _ _).mp
  rw [ssMagnitude]
  exact natLeft r.natAbs s.natAbs ((coGraph _ _).mpr h)
theorem exactProduct {r s:Int} (h:RC r s) : RC (ss r s) (Int.mul r s) := by
  apply (coGraph _ _).mp
  rw [ssMagnitude]
  change GC (r.natAbs*r.natAbs+s.natAbs*s.natAbs) (r*s).natAbs
  rw [natAbsMulCF]
  exact natProduct r.natAbs s.natAbs ((coGraph _ _).mpr h)
end Peanlib.FermatSqCoprime
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  for (source,proof) in #[(`Int.isCoprime_of_sq_sum,`Peanlib.FermatSqCoprime.exactLeft),(`Int.isCoprime_of_sq_sum',`Peanlib.FermatSqCoprime.exactProduct)] do
    let o ← getConstInfo source
    let p ← getConstInfo proof
    let .ok true := Kernel.isDefEq env {} o.type p.type | throwError "type mismatch {source}"
    let ax ← collectAxioms proof
    unless ax.isEmpty do throwError "axioms {proof}: {ax}"
    logInfo m!"normalized exact zero-axiom {source} <- {proof}"
