import FermatBasicsReplay
import FermatBasicSupport
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
set_option maxRecDepth 16384
namespace Peanlib.FermatBasic
open Peanlib.ENatPow Peanlib.Compare Peanlib.LucasSupport Peanlib.ZModInt
theorem zeroG : GF 0 := by
  intro a b c x y z ha hb hc hx hy hz e
  exact FermatBasicsReplay.exportedNegative (fun claim _=>claim a b c x y z ha hb hc hx hy hz e)
theorem noOneG : ¬ GF 1 := by
  intro h
  exact FermatBasicsReplay.exportedNegative (fun _ t=>t (fun claim _=>claim h))
theorem noTwoG : ¬ GF 2 := by
  intro h
  exact FermatBasicsReplay.exportedNegative (fun _ t=>t (fun _ t=>t (fun claim _=>claim h)))
theorem monoG (m n : Nat) (hd : nDvd m n) (H : GF m) : GF n := by
  intro a b c x y z ha hb hc hx hy hz e
  exact FermatBasicsReplay.exportedNegative (fun _ t=>t (fun _ t=>t (fun _ t=>t (fun claim _=>claim m n hd H a b c x y z ha hb hc hx hy hz e))))
theorem oddPrimeG (H : ∀ p:Nat,NPr p→GOdd p→GF p) (n:Nat) (hn:nle 3 n) : GF n := by
  intro a b c x y z ha hb hc hx hy hz e
  exact FermatBasicsReplay.exportedNegative (fun _ t=>t (fun _ t=>t (fun _ t=>t (fun _ claim=>claim H n hn a b c x y z ha hb hc hx hy hz e))))
theorem expZero : NF 0 := toNative zeroG
theorem expOneFalse : ¬ NF 1 := fun h=>noOneG (toGraph h)
theorem expTwoFalse : ¬ NF 2 := fun h=>noTwoG (toGraph h)
theorem expMono {m n : Nat} (h : m∣n) (H : NF m) : NF n :=
  toNative (monoG m n ((nDvdIff _ _).mpr h) (toGraph H))
theorem oddPrimes (h : ∀ p:Nat,znatPrime p→OddN p→NF p) : ∀ n:Nat,3≤n→NF n :=
  fun n hn=>toNative (oddPrimeG (fun p hp ho=>toGraph (h p (prFromGraph p hp) (oddNative ho))) n ((nleIff _ _).mpr hn))
end Peanlib.FermatBasic
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  for (source,proof) in [(`fermatLastTheoremFor_zero,`Peanlib.FermatBasic.expZero),(`not_fermatLastTheoremFor_one,`Peanlib.FermatBasic.expOneFalse),(`not_fermatLastTheoremFor_two,`Peanlib.FermatBasic.expTwoFalse),(`FermatLastTheoremFor.mono,`Peanlib.FermatBasic.expMono),(`FermatLastTheorem.of_odd_primes,`Peanlib.FermatBasic.oddPrimes)] do
    let o ← getConstInfo source
    let p ← getConstInfo proof
    let .ok true := Kernel.isDefEq env {} o.type p.type | throwError "type mismatch {source}"
    let ax ← collectAxioms proof
    unless ax.isEmpty do throwError "axioms {proof}: {ax}"
    logInfo m!"normalized exact zero-axiom {source} <- {proof}"
