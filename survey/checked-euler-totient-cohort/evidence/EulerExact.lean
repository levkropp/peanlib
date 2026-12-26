import Replay
import EulerHost
namespace Peanlib.EulerExact
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.FermatPowerView Peanlib.EulerHost
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
theorem exact_main {x n:Nat} (h:Nat.gcd x n=1) : Nat.pow x (phiNat n)%n=1%n := by
  apply Stable.take;intro deny;apply Replay.exportedNegative
  intro app rest;apply rest;intro euler other
  exact deny ((nModEqIff _ _ _).mp (euler n x (phiNat n) (Nat.pow x (phiNat n)) (copSwap n x h) (totWitness app n) (powerWitness app x _)))
theorem exact_one {x n:Nat} (hn:1<n) (h:Nat.gcd x n=1) : Nat.pow x (phiNat n)%n=1 := by
  apply Stable.take;intro deny;apply Replay.exportedNegative
  intro app rest;apply rest;intro euler other
  exact deny (((nModEqIff _ _ _).mp (euler n x (phiNat n) (Nat.pow x (phiNat n)) (copSwap n x h) (totWitness app n) (powerWitness app x _))).trans (smallMod (Nat.lt_trans (Nat.zero_lt_succ 0) hn) hn))
theorem exact_add {x k n:Nat} (hn:1<n) (h:Nat.gcd x n=1) : Nat.pow x (k+phiNat n)%n=Nat.pow x k%n := by
  apply Stable.take;intro deny;apply Replay.exportedNegative
  intro app rest;apply rest;intro euler rest;apply rest;intro addPeriod other
  let t:=phiNat n
  have p := euler n x t (Nat.pow x t) (copSwap n x h) (totWitness app n) (powerWitness app x t)
  exact deny ((nModEqIff _ _ _).mp (addPeriod n x t k (Nat.pow x t) (Nat.pow x k) (Nat.pow x (k+t)) p (powerWitness app x t) (powerWitness app x k) (powerWitness app x (k+t))))
theorem exact_mul {x k l n:Nat} (hn:1<n) (h:Nat.gcd x n=1) : Nat.pow x (k+l*phiNat n)%n=Nat.pow x k%n := by
  apply Stable.take;intro deny;apply Replay.exportedNegative
  intro app rest;apply rest;intro euler rest;apply rest;intro addPeriod rest;apply rest;intro multiple reduce
  let t:=phiNat n
  have p := euler n x t (Nat.pow x t) (copSwap n x h) (totWitness app n) (powerWitness app x t)
  exact deny ((nModEqIff _ _ _).mp (multiple n x t k (Nat.pow x t) (Nat.pow x k) p (powerWitness app x t) (powerWitness app x k) l (Nat.pow x (k+l*t)) (powerWitness app x (k+l*t))))
theorem exact_reduce {x k n:Nat} (hn:1<n) (h:Nat.gcd x n=1) : Nat.pow x k%n=Nat.pow x (k%phiNat n)%n := by
  apply Stable.take;intro deny;apply Replay.exportedNegative
  intro app rest;apply rest;intro euler rest;apply rest;intro addPeriod rest;apply rest;intro multiple reduce
  let t:=phiNat n
  exact deny ((nModEqIff _ _ _).mp (reduce n x t k (k%t) (Nat.pow x t) (Nat.pow x k) (Nat.pow x (k%t)) (copSwap n x h) (totWitness app n) ((nmodIff _ _ _).mpr rfl) (powerWitness app x t) (powerWitness app x k) (powerWitness app x (k%t))))
end Peanlib.EulerExact
#print axioms Peanlib.EulerExact.exact_main
#print axioms Peanlib.EulerExact.exact_one
#print axioms Peanlib.EulerExact.exact_add
#print axioms Peanlib.EulerExact.exact_mul
#print axioms Peanlib.EulerExact.exact_reduce
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  for (source,proof) in [(`Nat.ModEq.pow_totient,`Peanlib.EulerExact.exact_main),(`Nat.pow_totient_mod_eq_one,`Peanlib.EulerExact.exact_one),(`Nat.pow_add_totient_mod_eq,`Peanlib.EulerExact.exact_add),(`Nat.pow_add_mul_totient_mod_eq,`Peanlib.EulerExact.exact_mul),(`Nat.pow_totient_mod,`Peanlib.EulerExact.exact_reduce)] do
    let some (.thmInfo raw) := env.find? source | throwError "source missing"
    let some (.thmInfo clean) := env.find? proof | throwError "proof missing"
    let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "original type mismatch: {raw.type} vs {clean.type}"
    unless (← collectAxioms proof).isEmpty do throwError "saved theorem axioms"
    let mut deps : Array Name := #[]
    for c in raw.type.getUsedConstants do
      for ax in ← collectAxioms c do
        unless deps.contains ax do deps:=deps.push ax
    logInfo m!"EXACT_OK {source} {proof} RAW_DEPS {deps}"
