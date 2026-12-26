import Replay
import QuadraticFormalLinks
import QuadraticHost
import QuadraticUnitHost
namespace Peanlib.QuadraticExact
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.FermatPowerView Peanlib.ZModBridge Peanlib.ZModExtBridge Peanlib.QuadraticHost Peanlib.QuadraticUnits
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
theorem exact_criterion (p:Nat) [hp:Fact (factorPrime p)] {a:ZMod p} (ha:a≠zzero p) : cleanSquare p a↔zpow p (p/2) a=zone p := by
  have pos:0<p:=Nat.lt_trans (Nat.zero_lt_succ _) (factorPrimeLower _ hp.out)
  constructor
  · intro square
    apply Decidable.byContradiction
    intro deny
    apply Peanlib.QuadraticLinks.exportedNegative
    intro app rest;apply rest;intro criterion other
    have h := criterion a.val p (p/2) (Nat.pow a.val (p/2)) (primePAFromValue _ hp.out) (nonzeroPA p pos a ha) ((ndivIff _ _ _).mpr rfl) (powerWitness app _ _)
    apply h
    intro forward backward
    exact deny (powOneFrom p pos a _ (forward (squareToPA p pos a square)))
  · intro pow
    apply squareFromPA p pos a
    intro deny
    apply Peanlib.QuadraticLinks.exportedNegative
    intro app rest;apply rest;intro criterion other
    have h := criterion a.val p (p/2) (Nat.pow a.val (p/2)) (primePAFromValue _ hp.out) (nonzeroPA p pos a ha) ((ndivIff _ _ _).mpr rfl) (powerWitness app _ _)
    apply h
    intro forward backward
    exact (backward (powOneTo p pos a _ pow)) deny
theorem exact_dichotomy (p:Nat) [hp:Fact (factorPrime p)] {a:ZMod p} (ha:a≠zzero p) : zpow p (p/2) a=zone p ∨ zpow p (p/2) a=zneg p (zone p) := by
  have pos:0<p:=Nat.lt_trans (Nat.zero_lt_succ _) (factorPrimeLower _ hp.out)
  by_cases h:zpow p (p/2) a=zone p
  · exact Or.inl h
  · apply Or.inr
    apply Decidable.byContradiction
    intro deny
    apply Peanlib.QuadraticLinks.exportedNegative
    intro app rest;apply rest;intro criterion dich
    have D := dich a.val p (p-1) (p/2) (Nat.pow a.val (p/2)) (primePAFromValue _ hp.out) (nonzeroPA p pos a ha) ((nsubIff _ _ _).mpr rfl) ((ndivIff _ _ _).mpr rfl) (powerWitness app _ _)
    exact h (powOneFrom p pos a _ (D (fun hn=>deny (powNegFrom p (factorPrimeLower _ hp.out) a _ hn))))
theorem exact_units (p:Nat) [hp:Fact (factorPrime p)] (a:zunits p hp.out) : (∃ b:zunits p hp.out,zunitPow p hp.out 2 b=a)↔zunitPow p hp.out (p/2) a=zunitOne p hp.out := by
  have pos:0<p:=Nat.lt_trans (Nat.zero_lt_succ _) (factorPrimeLower _ hp.out)
  have ha:=unitNonzero p hp.out a
  constructor
  · intro hs
    obtain ⟨b,e⟩:=hs
    have valEq:zpow p 2 b.val=a.val:=congrArg Units.val e
    have square:cleanSquare p a.val:=⟨b.val,valEq.symm.trans (powTwo p pos b.val)⟩
    apply Units.ext
    change zpow p (p/2) a.val=zone p
    apply Decidable.byContradiction
    intro deny
    apply Peanlib.QuadraticLinks.exportedNegative
    intro app rest;apply rest;intro criterion other
    have h := criterion a.val.val p (p/2) (Nat.pow a.val.val (p/2)) (primePAFromValue _ hp.out) (nonzeroPA p pos a.val ha) ((ndivIff _ _ _).mpr rfl) (powerWitness app _ _)
    apply h
    intro forward backward
    exact deny (powOneFrom p pos a.val _ (forward (squareToPA p pos a.val square)))
  · intro pow
    have valPow:zpow p (p/2) a.val=zone p:=congrArg Units.val pow
    apply unitSquareFrom p hp.out a
    apply squareFromPA p pos a.val
    intro deny
    apply Peanlib.QuadraticLinks.exportedNegative
    intro app rest;apply rest;intro criterion other
    have h := criterion a.val.val p (p/2) (Nat.pow a.val.val (p/2)) (primePAFromValue _ hp.out) (nonzeroPA p pos a.val ha) ((ndivIff _ _ _).mpr rfl) (powerWitness app _ _)
    apply h
    intro forward backward
    exact (backward (powOneTo p pos a.val _ valPow)) deny
end Peanlib.QuadraticExact
#print axioms Peanlib.QuadraticExact.exact_criterion
#print axioms Peanlib.QuadraticExact.exact_dichotomy
#print axioms Peanlib.QuadraticExact.exact_units
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  for (source,proof) in [(`ZMod.euler_criterion,`Peanlib.QuadraticExact.exact_criterion),(`ZMod.pow_div_two_eq_neg_one_or_one,`Peanlib.QuadraticExact.exact_dichotomy),(`ZMod.euler_criterion_units,`Peanlib.QuadraticExact.exact_units)] do
    let some (.thmInfo raw) := env.find? source | throwError "source missing"
    let some (.thmInfo clean) := env.find? proof | throwError "proof missing"
    let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "original type mismatch: {raw.type} vs {clean.type}"
    unless (← collectAxioms proof).isEmpty do throwError "saved theorem axioms"
    let mut deps : Array Name := #[]
    for c in raw.type.getUsedConstants do
      for ax in ← collectAxioms c do
        unless deps.contains ax do deps:=deps.push ax
    logInfo m!"EXACT_OK {source} {proof} RAW_DEPS {deps}"
