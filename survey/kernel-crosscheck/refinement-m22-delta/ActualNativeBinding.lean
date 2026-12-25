import ClosedAuthority
import NativeRules
open Lean Lean4Lean SleanAuthority
def levelExpr : VLevel → Level
  | .zero => .zero
  | .succ u => .succ (levelExpr u)
  | .max u v => .max (levelExpr u) (levelExpr v)
  | .imax u v => .imax (levelExpr u) (levelExpr v)
  | .param i => .param (Name.num .anonymous i)
def rawModel : VExpr → Expr
  | .bvar i => .bvar i
  | .sort u => .sort (levelExpr u)
  | .const c us => .const c (us.map levelExpr)
  | .app a b => .app (rawModel a) (rawModel b)
  | .lam a b => .lam .anonymous (rawModel a) (rawModel b) .default
  | .forallE a b => .forallE .anonymous (rawModel a) (rawModel b) .default
run_cmd do
  let env ← getEnv
  for (name,eq) in finiteRules do
    let some ci := env.find? name | throwError "missing stock rule {name}"
    unless ci.levelParams.isEmpty && eq.uvars==0 do throwError "unexpected universes {name}"
    let #[ty,lhs,rhs] := ci.type.getAppArgs | throwError "not Eq {name}"
    let l := rawModel eq.lhs
    let r := rawModel eq.rhs
    let t := rawModel eq.type
    let .ok lt := Kernel.check env {} l | throwError "model lhs ill typed {name}"
    let .ok rt := Kernel.check env {} r | throwError "model rhs ill typed {name}"
    for (a,b) in [(lt,t),(rt,t),(ty,t),(lhs,l),(rhs,r),(l,r)] do
      let .ok true := Kernel.isDefEq env {} a b | throwError "model/raw equation mismatch {name}"
    unless (← collectAxioms name).isEmpty do throwError "axiom dependency {name}"
    logInfo m!"{name}: exact finite typed model/raw stock equation bound, zero axioms"