import Replay
import LogGoTrace
namespace Peanlib.LogGoExact
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.FermatPowerView Peanlib.LogGoHost
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Replay.exportedNegative | throwError "missing PA export"
  let ty := mkConst `Peanlib.LogGoHost.Bundle
  let .ok true := Kernel.isDefEq env {} raw.type ty | throwError "complete logarithm PA graph bundle mismatch"
  addDecl (.thmDecl {name:=`Peanlib.LogGoExact.laws,levelParams:=[],type:=ty,value:=mkConst `Replay.exportedNegative})

theorem floorExact : ∀ {b n fuel : Nat}, 1<b → n≠0 → n<Nat.pow b fuel →
    (Nat.log.go n b fuel).1 = n / Nat.pow b (Nat.log.go n b fuel).2 ∧ Nat.pow b (Nat.log.go n b fuel).2 ≤ n ∧ n < Nat.pow b ((Nat.log.go n b fuel).2+1) := by
  intro b n fuel hb hn hf
  apply Decidable.byContradiction; intro deny
  apply laws; intro append others; apply others; intro floor _
  apply withTrace append Nat.log.go FloorFields floorFields n b fuel
  intro ba bs qa qs ea es total transitions row
  have spec := floor n fuel ba bs qa qs ea es ((nLtIff _ _).mpr (Nat.pos_of_ne_zero hn)) total transitions fuel ((nLeIff _ _).mpr (Nat.le_refl _)) b _ _ row ((nLtIff _ _).mpr hb) (rangeNative hf)
  apply spec _ _ (powerWitness append b (Nat.log.go n b fuel).2) (powerWitness append b (Nat.log.go n b fuel).2.succ)
  intro hq rest; apply rest; intro hlo hhi
  exact deny ⟨(ndivIff _ _ _).mp hq,(nLeIff _ _).mp hlo,(nLtIff _ _).mp hhi⟩

theorem ceilExact : ∀ {n b fuel : Nat}, 1<n → 1<b → n<Nat.pow b fuel →
    (Nat.clog.go n b fuel).1 = Nat.pow b ((Nat.clog.go n b fuel).2+1) / n ∧ Nat.pow b (Nat.clog.go n b fuel).2 < n ∧ n ≤ Nat.pow b ((Nat.clog.go n b fuel).2+1) := by
  intro n b fuel hn hb hf
  apply Decidable.byContradiction; intro deny
  apply laws; intro append others; apply others; intro _ ceil
  apply withTrace append Nat.clog.go CeilFields ceilFields n b fuel
  intro ba bs qa qs ea es total transitions row
  have spec := ceil n fuel ba bs qa qs ea es ((nLtIff _ _).mpr hn) total transitions fuel ((nLeIff _ _).mpr (Nat.le_refl _)) b _ _ row ((nLtIff _ _).mpr hb) (rangeNative hf)
  apply spec _ _ (powerWitness append b (Nat.clog.go n b fuel).2) (powerWitness append b (Nat.clog.go n b fuel).2.succ)
  intro hq rest; apply rest; intro hlo hhi
  exact deny ⟨(ndivIff _ _ _).mp hq,(nLtIff _ _).mp hlo,(nLeIff _ _).mp hhi⟩
end Peanlib.LogGoExact
#print axioms Peanlib.LogGoExact.floorExact
#print axioms Peanlib.LogGoExact.ceilExact
