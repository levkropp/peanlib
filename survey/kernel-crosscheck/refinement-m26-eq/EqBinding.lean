import EqCompose
import Replay
open Lean Lean4Lean
namespace EqBinding
def levelExpr (ps : List Name) : VLevel→Level
  | .zero=>.zero
  | .succ u=>.succ (levelExpr ps u)
  | .max a b=>.max (levelExpr ps a) (levelExpr ps b)
  | .imax a b=>.imax (levelExpr ps a) (levelExpr ps b)
  | .param i=>.param (ps[i]?.getD .anonymous)
def raw (ps:List Name) : VExpr→Expr
  | .bvar i=>.bvar i
  | .sort u=>.sort (levelExpr ps u)
  | .const c ls=>.const c (ls.map (levelExpr ps))
  | .app a b=>.app (raw ps a) (raw ps b)
  | .lam a b=>.lam .anonymous (raw ps a) (raw ps b) .default
  | .forallE a b=>.forallE .anonymous (raw ps a) (raw ps b) .default
run_cmd do
  let env ← getEnv
  let some ci := env.find? ``Eq | throwError "missing Eq"
  unless ci.levelParams.length==1 do throwError "wrong Eq universes"
  let t := raw ci.levelParams EqCompose.eqType
  let .ok _ := Kernel.check env {} t | throwError "model Eq type ill typed"
  let .ok true := Kernel.isDefEq env {} t ci.type | throwError "exact stock Eq type mismatch"
  unless (← collectAxioms ``Eq).isEmpty do throwError "Eq axioms"
  logInfo "Exact stock polymorphic Eq constructor type matched, zero axioms"
end EqBinding