import FermatPrimeDvdReplay
import FermatPrimeDvdSupport
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
namespace Peanlib.FermatPrimeDvd
open Peanlib.IntPrime Peanlib.ZModInt Peanlib.IntXgcd Peanlib.Compare Peanlib.ENatPow Peanlib.FermatBasic Peanlib.FermatIntEquiv Peanlib.SignedMagnitude Peanlib.SignedEncoding
theorem exactDvd {n:Nat} {p:Int} (hp:iPrime p) {a b c:Int}
    (ha:p∣a) (hb:p∣b) (h:Int.add (Int.add (Int.pow a n) (Int.pow b n)) (Int.pow c n)=0) : p∣c := by
  let r:=n%2
  let x:=encode (Int.pow a n)
  let y:=encode (Int.pow b n)
  let z:=encode (Int.pow c n)
  have hr:nRem n 2 r := (nmodIff _ _ _).mpr rfl
  apply (dvdMagnitudeCF _ _).mpr
  apply (nDvdIff _ _).mp
  exact FermatPrimeDvdReplay.exportedNegative p.natAbs n a.natAbs b.natAbs c.natAbs
    (Nat.pow a.natAbs n) (Nat.pow b.natAbs n) (Nat.pow c.natAbs n)
    r x.pos x.neg y.pos y.neg z.pos z.neg
    (primeGraph p hp) ((nDvdIff _ _).mpr ((dvdMagnitudeCF _ _).mp ha))
    ((nDvdIff _ _).mpr ((dvdMagnitudeCF _ _).mp hb))
    (powReal _ _) (powReal _ _) (powReal _ _) hr (powerView a n r hr) (powerView b n r hr) (powerView c n r hr)
    (sumZeroGraph _ _ _ h)
end Peanlib.FermatPrimeDvd
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `dvd_c_of_prime_of_dvd_a_of_dvd_b_of_FLT
  let proof := `Peanlib.FermatPrimeDvd.exactDvd
  let o ← getConstInfo source
  let p ← getConstInfo proof
  let .ok true := Kernel.isDefEq env {} o.type p.type | throwError "type mismatch {source}"
  let ax ← collectAxioms proof
  unless ax.isEmpty do throwError "axioms {proof}: {ax}"
  logInfo m!"normalized exact zero-axiom {source} <- {proof}"
