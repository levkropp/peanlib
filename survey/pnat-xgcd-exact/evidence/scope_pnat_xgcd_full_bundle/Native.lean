import Replay
import Support
import Lean.Elab.Command
namespace Peanlib.PNatXgcdNative
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.PNatXgcdTraceView Peanlib.PNatXgcdSupport
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Replay.exportedNegative | throwError "proof missing"
  let ty := mkConst `Peanlib.PNatXgcdTraceView.Bundle
  let .ok true := Kernel.isDefEq env {} raw.type ty | throwError "PA natural Euclidean matrix complete trace interpretation mismatch"
  addDecl (.thmDecl {name := `Peanlib.PNatXgcdNative.laws,levelParams := [],type := ty,value := mkConst `Replay.exportedNegative})
theorem get_inj : TupleInjLaw := by
  apply Stable.take; intro deny; apply laws
  intro claim _remaining
  exact deny claim
theorem get_terminal : TerminalBuild := by
  apply Stable.take; intro deny; apply laws
  intro _ignored rest; apply rest; intro claim _remaining
  exact deny claim
theorem get_edge : EdgeBuild := by
  apply Stable.take; intro deny; apply laws
  intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro claim _remaining
  exact deny claim
theorem get_base : TraceBaseLaw := by
  apply Stable.take; intro deny; apply laws
  intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro claim _remaining
  exact deny claim
theorem get_extend : TraceExtendLaw := by
  apply Stable.take; intro deny; apply laws
  intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro claim _remaining
  exact deny claim
theorem get_terminalLaw : TerminalLaw := by
  apply Stable.take; intro deny; apply laws
  intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro claim _remaining
  exact deny claim
theorem get_nonterminalLaw : NonterminalLaw := by
  apply Stable.take; intro deny; apply laws
  intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro claim _remaining
  exact deny claim
theorem get_invariant : InvariantLaw := by
  apply Stable.take; intro deny; apply laws
  intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro claim _remaining
  exact deny claim
theorem get_total : TotalLaw := by
  apply Stable.take; intro deny; apply laws
  intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro claim _remaining
  exact deny claim
theorem get_functional : FunctionalLaw := by
  apply Stable.take; intro deny; apply laws
  intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro claim _remaining
  exact deny claim
theorem get_props : GcdPropsLaw := by
  apply Stable.take; intro deny; apply laws
  intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro claim _remaining
  exact deny claim
theorem get_gcdGraph : GcdGraphLaw := by
  apply Stable.take; intro deny; apply laws
  intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro claim _remaining
  exact deny claim
theorem get_coeA : CoeALaw := by
  apply Stable.take; intro deny; apply laws
  intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro claim _remaining
  exact deny claim
theorem get_coeB : CoeBLaw := by
  apply Stable.take; intro deny; apply laws
  intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro claim _remaining
  exact deny claim
theorem get_special : SpecialLaw := by
  apply Stable.take; intro deny; apply laws
  intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored rest; apply rest; intro _ignored claim
  exact deny claim
def certificate : Cert := ⟨get_inj,get_terminal,get_edge,get_base,get_extend,get_terminalLaw,get_nonterminalLaw,get_invariant,get_total,get_functional,get_props,get_gcdGraph,get_coeA,get_coeB,get_special⟩
end Peanlib.PNatXgcdNative
#print axioms Peanlib.PNatXgcdNative.laws
#print axioms Peanlib.PNatXgcdNative.certificate
