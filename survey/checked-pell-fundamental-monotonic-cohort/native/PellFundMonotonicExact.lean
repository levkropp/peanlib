import PellFundMonotonicNative
import PellFundMonotonicCompleteFormal
import Lean.Util.CollectAxioms
namespace Peanlib.PellFundMonotonicExact
open Peanlib.CheckedPell Peanlib.PellFundNative Peanlib.PellZPowerSupport Peanlib.PellPositiveVariantNative Peanlib.PellFundMonotonicNative
theorem checked : MonoBundle := Peanlib.PellFundMonotonicCompleteFormal.exportedNegative
theorem exactMono : ∀ {d:Int} {a:Sol d}, Fund a → ∀ {m n:Int}, Int.lt m n → Int.lt (syzpow a m) (syzpow a n) := fun {d} {a} h {m n} hn => @mono checked d a h m n hn
theorem exactIff : ∀ {d:Int} {a:Sol d}, Fund a → ∀ m n:Int, Int.lt (syzpow a m) (syzpow a n) ↔ Int.lt m n := monoIff checked
theorem exactOne : ∀ {d:Int} {a:Sol d}, Fund a → ∀ n:Int, szpow a n=sone d ↔ n=0 := isOne checked
theorem exactNotNeg : ∀ {d:Int} {a:Sol d}, Fund a → ∀ {n n':Int}, szpow a n≠sneg (szpow a n') := fun {d} {a} h {m n} => @notNeg checked d a h m n
end Peanlib.PellFundMonotonicExact
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  for (source,proof) in #[(`Pell.IsFundamental.y_strictMono,`Peanlib.PellFundMonotonicExact.exactMono),
      (`Pell.IsFundamental.zpow_y_lt_iff_lt,`Peanlib.PellFundMonotonicExact.exactIff),
      (`Pell.IsFundamental.zpow_eq_one_iff,`Peanlib.PellFundMonotonicExact.exactOne),
      (`Pell.IsFundamental.zpow_ne_neg_zpow,`Peanlib.PellFundMonotonicExact.exactNotNeg)] do
    let some (.thmInfo raw) := env.find? source | throwError "missing actual source {source}"
    let some (.thmInfo saved) := env.find? proof | throwError "missing saved {proof}"
    let .ok true := Kernel.isDefEq env {} raw.type saved.type | throwError "actual original type mismatch {source}"
    unless (← collectAxioms proof).isEmpty do throwError "saved proof axioms {proof}"
    logInfo m!"exact original type: {source}"
#print axioms Peanlib.PellFundMonotonicExact.exactMono
#print axioms Peanlib.PellFundMonotonicExact.exactIff
#print axioms Peanlib.PellFundMonotonicExact.exactOne
#print axioms Peanlib.PellFundMonotonicExact.exactNotNeg
