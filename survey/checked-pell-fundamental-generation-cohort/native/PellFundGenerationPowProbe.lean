import PellFundGenerationNative
open Peanlib.CheckedQuad Peanlib.CheckedPell Peanlib.PellPowerNativeGraph Peanlib.PellZPowerSupport
namespace Peanlib.PellFundGenerationPowProbe
def rawPow {d:Int} (a:Pell.Solution₁ d) (n:Nat):Pell.Solution₁ d := a^n
def cleanPow {d:Int} (a:Sol d) (n:Nat):Sol d := snpow a n
def underlyingPow {d:Int} (a:Sol d) (n:Nat):Sol d :=
  ⟨qpow a.val n,by rw [←valNPow];exact (snpow a n).property⟩
theorem cleanPowEq {d:Int} (a:Sol d) (n:Nat):snpow a n=underlyingPow a n := Subtype.ext (valNPow a n)
end Peanlib.PellFundGenerationPowProbe
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let .defnInfo a ← getConstInfo ``Peanlib.PellFundGenerationPowProbe.rawPow | throwError "missing raw"
  for p in #[``Peanlib.PellFundGenerationPowProbe.cleanPow,``Peanlib.PellFundGenerationPowProbe.underlyingPow] do
    let .defnInfo b ← getConstInfo p | throwError "missing clean"
    let .ok ok := Kernel.isDefEq env {} a.value b.value | throwError "kernel error"
    logInfo m!"{p} {ok}"
#print axioms Peanlib.PellFundGenerationPowProbe.underlyingPow
#print axioms Peanlib.PellFundGenerationPowProbe.cleanPowEq
