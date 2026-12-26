import PepinReplay
import PepinSupport
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
set_option maxRecDepth 16384
namespace Peanlib.PepinExact
open Peanlib.LucasSupport Peanlib.ENatPow Peanlib.Compare Peanlib.ZModInt Peanlib.ZModBridge Peanlib.ZModExtBridge
theorem indexG (n u k V N X : Nat) (h1:P 2 n u) (h2:NSub u 1 k) (h3:P 2 k V)
    (h4:P 2 u N) (h5:P 3 V X) (h6:M N.succ X N) : NPr N.succ := by
  intro no
  exact PepinReplay.exportedNegative (fun claim _=>claim n u k V N X h1 h2 h3 h4 h5 h6 no)
theorem quotientG (n u N q X : Nat) (h1:P 2 n u) (h2:P 2 u N) (h3:nQuot N 2 q)
    (h4:P 3 q X) (h5:M N.succ X N) : NPr N.succ := by
  intro no
  exact PepinReplay.exportedNegative (fun _ claim=>claim n u N q X h1 h2 h3 h4 h5 no)
theorem pepin (n:Nat) (h : zpow (F n) (half n) (zcast (F n) 3) = zneg (F n) (zone (F n))) :
    znatPrime (F n) := by
  let u := Nat.pow 2 n
  let N := Nat.pow 2 u
  let k := u-1
  let V := Nat.pow 2 k
  exact prFromGraph N.succ (indexG n u k V N (Nat.pow 3 V) (powReal 2 n)
    ((nsubIff u 1 k).mpr rfl) (powReal 2 k) (powReal 2 u) (powReal 3 V) (modNeg N V h))
theorem pepinQuot (n:Nat) (h : zpow (F n) ((F n - 1)/2) (zcast (F n) 3) = zneg (F n) (zone (F n))) :
    znatPrime (F n) := by
  let u := Nat.pow 2 n
  let N := Nat.pow 2 u
  let q := N/2
  exact prFromGraph N.succ (quotientG n u N q (Nat.pow 3 q) (powReal 2 n) (powReal 2 u)
    ((ndivIff N 2 q).mpr rfl) (powReal 3 q) (modNeg N q h))
end Peanlib.PepinExact
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  for (source,proof) in [(`Nat.pepin_primality,`Peanlib.PepinExact.pepin),(`Nat.pepin_primality',`Peanlib.PepinExact.pepinQuot)] do
    let o ← getConstInfo source
    let p ← getConstInfo proof
    let .ok true := Kernel.isDefEq env {} o.type p.type | throwError "type mismatch {source}"
    let ax ← collectAxioms proof
    unless ax.isEmpty do throwError "axioms {proof}: {ax}"
    logInfo m!"normalized exact zero-axiom {source} <- {proof}"
