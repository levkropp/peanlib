import Replay
import ChooseGcdMinPrime
namespace Peanlib.ChooseGcdNonPowerExact
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.PrimorialChooseView Peanlib.FermatPowerView Peanlib.ChooseGcdHost
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
abbrev PowerLaw := ∀ p k n g m : Nat, PrimePA p→k≠0→PowPA p k n→RowGcd n g→MinFacGraph n m→NPair (DvdGraphPA m g) (NPair (¬DvdGraphPA (m*m) g) (g=m))
abbrev NonPowerLaw := ∀ n g : Nat, NLt 1 n→RowGcd n g→¬PrimePowPA n→g=1
abbrev VJoint (p n e q : Nat) := NPair (NLe p 1→e=0) (NPair (n=0→e=0) (NPair (NEx fun u=>NPair (PowPA p e u) (u*q=n)) (NLt 1 p→n≠0→¬DvdGraphPA p q)))
abbrev V (p n e : Nat) := NEx fun q=>VJoint p n e q
abbrev PureLaw := ∀ p n k w : Nat, PrimePA p→NLt 0 n→V p n k→PowPA p k w→AllDiv n p→n=w
abbrev Bundle := NPair AppendLaw (NPair PrimeMulPALaw NonPowerLaw)
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Replay.exportedNegative | throwError "missing PA export"
  let ty := mkConst `Peanlib.ChooseGcdNonPowerExact.Bundle
  let .ok true := Kernel.isDefEq env {} raw.type ty | throwError "full binomial gcd PA bundle mismatch"
  addDecl (.thmDecl {name:=`Peanlib.ChooseGcdNonPowerExact.laws,levelParams:=[],type:=ty,value:=mkConst `Replay.exportedNegative})

theorem noPower : ∀ {n : Nat},1<n→¬CleanPrimePow n→cleanRowGcd n=1 := by
  intro n hn noNative
  apply Decidable.byContradiction; intro deny
  apply laws; intro append rest; apply rest; intro primeMul nonpower
  have noPA : ¬PrimePowPA n := by
    intro h; apply h; intro p hp; apply hp; intro k hk; apply hk; intro pp rest; apply rest; intro kp pw
    exact noNative ⟨p,k,factorToGenericPrime primeMul p (primePAValue p pp),(nLtIff _ _).mp kp,(powValue pw).symm⟩
  exact deny (nonpower n (cleanRowGcd n) ((nLtIff _ _).mpr hn) (rowGcdValue append n) noPA)
end Peanlib.ChooseGcdNonPowerExact
#print axioms Peanlib.ChooseGcdNonPowerExact.noPower
