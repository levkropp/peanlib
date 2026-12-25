import SubSound
import SubRules
open Lean Lean4Lean CompactDependent PermitsModel SubModel SubAuthority
namespace SubBinding
def sigRows : List (Name×VConstant) := [
  (`Nat,⟨0,type0⟩),
  (`Peanis.Term,⟨0,type0⟩),
  (`Peanis.Sub,⟨0,type0⟩),
  (`Nat.zero,⟨0,N⟩),
  (`Nat.succ,⟨0,(arr N N)⟩),
  (`Peanis.Term.var,⟨0,(arr N T)⟩),
  (`Peanis.Term.zero,⟨0,T⟩),
  (`Peanis.Term.succ,⟨0,(arr T T)⟩),
  (`Peanis.Term.add,⟨0,(arr T (arr T T))⟩),
  (`Peanis.Term.mul,⟨0,(arr T (arr T T))⟩),
  (`Peanis.Sub.mk,⟨0,(arr (arr N T) (arr (arr N N) S))⟩),
  (`Peanis.Sub.num,⟨0,(arr S (arr N T))⟩),
  (`Peanis.Sub.liftN,⟨0,(arr S S)⟩),
  (`Peanis.Sub.liftS,⟨0,(arr S S)⟩),
  (`Peanis.Term.sub,⟨0,(arr (arr N T) (arr T T))⟩),
  (`Peanis.Term.up,⟨0,(arr T T)⟩),
  (`Peanis.push,⟨0,pushType⟩),
  (`id,⟨1,idType⟩)
]
def levelExpr (params : List Name) : VLevel → Lean.Level
  | .zero => .zero
  | .succ u => .succ (levelExpr params u)
  | .max a b => .max (levelExpr params a) (levelExpr params b)
  | .imax a b => .imax (levelExpr params a) (levelExpr params b)
  | .param i => .param (params[i]?.getD .anonymous)
def rawExpr (params : List Name) : VExpr → Expr
  | .bvar i=>.bvar i
  | .sort u=>.sort (levelExpr params u)
  | .const n ls=>.const n (ls.map (levelExpr params))
  | .app a b=>.app (rawExpr params a) (rawExpr params b)
  | .lam a b=>.lam .anonymous (rawExpr params a) (rawExpr params b) .default
  | .forallE a b=>.forallE .anonymous (rawExpr params a) (rawExpr params b) .default

run_cmd do
  let env ← getEnv
  for (n,ci) in sigRows do
    let some d := env.find? n | throwError "missing stock signature {n}"
    unless d.levelParams.length==ci.uvars do throwError "level params {n}"
    let t:=rawExpr d.levelParams ci.type
    let .ok _ := Kernel.check env {} t | throwError "model ill typed {n}"
    let .ok true := Kernel.isDefEq env {} t d.type | throwError "signature mismatch {n}"
    unless (← collectAxioms n).isEmpty do throwError "signature axiom dependency {n}"
  logInfo m!"{sigRows.length} exact stock signature declarations bound, zero axioms"
  for (n,eq) in finiteRules do
    let some d := env.find? n | throwError "missing stock rule {n}"
    unless d.levelParams.length==eq.uvars do throwError "level params {n}"
    let #[ty,lhs,rhs] := d.type.getAppArgs | throwError "rule shape {n}"
    let t:=rawExpr d.levelParams eq.type
    let l:=rawExpr d.levelParams eq.lhs
    let r:=rawExpr d.levelParams eq.rhs
    let .ok lt := Kernel.check env {} l | throwError "lhs type {n}"
    let .ok rt := Kernel.check env {} r | throwError "rhs type {n}"
    for (a,b) in [(ty,t),(lhs,l),(rhs,r),(lt,t),(rt,t),(l,r)] do
      let .ok true := Kernel.isDefEq env {} a b | throwError "exact raw/model rule mismatch {n}"
    unless (← collectAxioms n).isEmpty do throwError "rule axiom dependency {n}"
    logInfo m!"{n}: exact typed stock rule bound zero axioms"
end SubBinding