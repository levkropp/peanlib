import Replay
import ChooseGcdMinPrime
namespace Peanlib.ChooseGcdPowerExact
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.PrimorialChooseView Peanlib.FermatPowerView Peanlib.ChooseGcdHost
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
abbrev PowerLaw := ∀ p k n g m : Nat, PrimePA p→k≠0→PowPA p k n→RowGcd n g→MinFacGraph n m→NPair (DvdGraphPA m g) (NPair (¬DvdGraphPA (m*m) g) (g=m))
abbrev NonPowerLaw := ∀ n g : Nat, NLt 1 n→RowGcd n g→¬PrimePowPA n→g=1
abbrev VJoint (p n e q : Nat) := NPair (NLe p 1→e=0) (NPair (n=0→e=0) (NPair (NEx fun u=>NPair (PowPA p e u) (u*q=n)) (NLt 1 p→n≠0→¬DvdGraphPA p q)))
abbrev V (p n e : Nat) := NEx fun q=>VJoint p n e q
abbrev PureLaw := ∀ p n k w : Nat, PrimePA p→NLt 0 n→V p n k→PowPA p k w→AllDiv n p→n=w
abbrev Bundle := NPair AppendLaw (NPair MinSearchLaws PowerLaw)
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Replay.exportedNegative | throwError "missing PA export"
  let ty := mkConst `Peanlib.ChooseGcdPowerExact.Bundle
  let .ok true := Kernel.isDefEq env {} raw.type ty | throwError "full binomial gcd PA bundle mismatch"
  addDecl (.thmDecl {name:=`Peanlib.ChooseGcdPowerExact.laws,levelParams:=[],type:=ty,value:=mkConst `Replay.exportedNegative})

theorem squareValue (m : Nat) : Nat.pow m 2=m*m := by change (1*m)*m=m*m; rw [Nat.one_mul]

theorem powerMain {n : Nat} (h : CleanPrimePow n) : cleanMinFac n∣cleanRowGcd n ∧ (¬Nat.pow (cleanMinFac n) 2∣cleanRowGcd n) ∧ cleanRowGcd n=cleanMinFac n := by
  obtain ⟨p,k,hp,hk,hn⟩ := h
  letI : Decidable (cleanMinFac n∣cleanRowGcd n) := cleanDvdDec _ _
  letI : Decidable (Nat.pow (cleanMinFac n) 2∣cleanRowGcd n) := cleanDvdDec _ _
  apply Decidable.byContradiction; intro deny
  apply laws; intro append rest; apply rest; intro search power
  apply power p k n (cleanRowGcd n) (cleanMinFac n) (primePAFromValue p (genericToFactorPrime p hp)) (Nat.ne_of_gt hk)
    (hn ▸ powerWitness append p k) (rowGcdValue append n) (minFacGraphValue search n)
  intro div rest; apply rest; intro noSquare eq
  exact deny ⟨(Peanlib.Compare.nDvdIff _ _).mp div,(fun hs=>noSquare ((Peanlib.Compare.nDvdIff _ _).mpr (squareValue _ ▸ hs))),eq⟩

theorem minDvd : ∀ {n : Nat},CleanPrimePow n→cleanMinFac n∣cleanRowGcd n := fun h=>(powerMain h).1
theorem minSqNo : ∀ {n : Nat},CleanPrimePow n→¬Nat.pow (cleanMinFac n) 2∣cleanRowGcd n := fun h=>(powerMain h).2.1
theorem gcdEqMin : ∀ {n : Nat},CleanPrimePow n→cleanRowGcd n=cleanMinFac n := fun h=>(powerMain h).2.2

end Peanlib.ChooseGcdPowerExact
#print axioms Peanlib.ChooseGcdPowerExact.minDvd
#print axioms Peanlib.ChooseGcdPowerExact.minSqNo
#print axioms Peanlib.ChooseGcdPowerExact.gcdEqMin
