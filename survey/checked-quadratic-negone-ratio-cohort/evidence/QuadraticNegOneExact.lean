import QuadraticNegOneFormal
import QuadraticHost
import QuadraticUnitHost
namespace Peanlib.QuadraticNegOneExact
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.FermatPowerView Peanlib.ZModBridge Peanlib.ZModExtBridge Peanlib.QuadraticHost Peanlib.QuadraticUnits
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
theorem negOneVal (p:Nat) (hp:1<p) : (zneg p (zone p)).val=p-1 := by
  cases p with
  | zero => exact False.elim (Nat.not_lt_zero _ hp)
  | succ n =>
    have pos:0<n.succ:=Nat.succ_pos _
    have r:1%n.succ=1:=smallMod pos hp
    change (n.succ-(1%n.succ))%n.succ=n.succ-1
    rw [r]
    exact smallMod pos (Nat.sub_lt pos (Nat.succ_pos 0))
theorem predeq (p:Nat) (hp:1<p) : (p-1).succ=p := by
  cases p with
  | zero => exact False.elim (Nat.not_lt_zero _ hp)
  | succ p => rfl
theorem residueTo (p:Nat) (h:p%4=3) : CongPA 4 p 3 := (nModEqIff _ _ _).mpr h
theorem residueFrom (p:Nat) (h:CongPA 4 p 3) : p%4=3 := (nModEqIff _ _ _).mp h

theorem exact_iff (p:Nat) [hp:Fact (factorPrime p)] : cleanSquare p (zneg p (zone p)) ↔ p%4≠3 := by
  have large:=factorPrimeLower _ hp.out
  have pos:0<p:=Nat.lt_trans (Nat.zero_lt_succ _) large
  let a:=zneg p (zone p)
  have av:a.val=p-1:=negOneVal p large
  constructor
  · intro hs hm
    apply Peanlib.QuadraticLinks.exportedNegative
    intro app rest
    have h:=Peanlib.QuadraticNegOneFormal.exportedNegative p (p-1) (p/2) (Nat.pow (p-1) (p/2)) (primePAFromValue _ hp.out) (predeq _ large) ((ndivIff _ _ _).mpr rfl) (powerWitness app _ _)
    apply h
    intro forward backward
    have sq:SquarePA p (p-1):=av ▸ squareToPA p pos a hs
    exact forward sq (residueTo p hm)
  · intro good
    apply squareFromPA p pos a
    intro deny
    apply Peanlib.QuadraticLinks.exportedNegative
    intro app rest
    have h:=Peanlib.QuadraticNegOneFormal.exportedNegative p (p-1) (p/2) (Nat.pow (p-1) (p/2)) (primePAFromValue _ hp.out) (predeq _ large) ((ndivIff _ _ _).mpr rfl) (powerWitness app _ _)
    apply h
    intro forward backward
    have sq:SquarePA p (p-1):=backward (fun c=>good (residueFrom p c))
    exact (av.symm ▸ sq) deny

theorem exact_pow (p:Nat) [hp:Fact (factorPrime p)] {y:ZMod p} (hy:zpow p 2 y=zneg p (zone p)) : p%4≠3 := by
  have large:=factorPrimeLower _ hp.out
  have pos:0<p:=Nat.lt_trans (Nat.zero_lt_succ _) large
  let a:=zneg p (zone p)
  have av:a.val=p-1:=negOneVal p large
  have hs:cleanSquare p a:=⟨y,hy.symm.trans (powTwo p pos y)⟩
  intro hm
  apply Peanlib.QuadraticLinks.exportedNegative
  intro app rest
  have h:=Peanlib.QuadraticNegOneFormal.exportedNegative p (p-1) (p/2) (Nat.pow (p-1) (p/2)) (primePAFromValue _ hp.out) (predeq _ large) ((ndivIff _ _ _).mpr rfl) (powerWitness app _ _)
  apply h
  intro forward backward
  have sq:SquarePA p (p-1):=av ▸ squareToPA p pos a hs
  exact forward sq (residueTo p hm)
end Peanlib.QuadraticNegOneExact
#print axioms Peanlib.QuadraticNegOneExact.exact_iff
#print axioms Peanlib.QuadraticNegOneExact.exact_pow
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  for (source,proof) in [(`ZMod.exists_sq_eq_neg_one_iff,`Peanlib.QuadraticNegOneExact.exact_iff),(`ZMod.mod_four_ne_three_of_sq_eq_neg_one,`Peanlib.QuadraticNegOneExact.exact_pow)] do
    let some (.thmInfo raw) := env.find? source | throwError "source missing"
    let some (.thmInfo clean) := env.find? proof | throwError "proof missing"
    let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "original type mismatch: {raw.type} vs {clean.type}"
    unless (← collectAxioms proof).isEmpty do throwError "saved theorem axioms"
    let mut deps : Array Name := #[]
    for c in raw.type.getUsedConstants do
      for ax in ← collectAxioms c do
        unless deps.contains ax do deps:=deps.push ax
    logInfo m!"EXACT_OK {source} {proof} RAW_DEPS {deps}"
