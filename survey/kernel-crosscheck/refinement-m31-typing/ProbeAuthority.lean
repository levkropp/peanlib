import CheckedSig
import Lean
open Lean Lean4Lean CompactDependent SleanCheckedSig
namespace ProbeAuthority
def eqTy : RExpr :=
  .pi (.sort (.param 0)) (.pi (.bvar 0) (.pi (.bvar 1) (.sort .zero)))
def reflTy : RExpr :=
  .pi (.sort (.param 0)) (.pi (.bvar 0)
    (.app (.app (.app (.const `Eq [.param 0]) (.bvar 1)) (.bvar 0)) (.bvar 0)))
def decls : List (Name×RConstant) :=
  [(`Eq,⟨1,eqTy⟩),(`Eq.refl,⟨1,reflTy⟩)]
def checked : CheckedSig := (build decls initial).getD initial
theorem built : (build decls initial).isSome=true := by decide
def env : VEnv := eraseEnv checked.sig
theorem ordered : env.Ordered := checked.ordered

def levelExpr (ps:List Name) : VLevel→Lean.Level
  | .zero=>.zero
  | .succ l=>.succ (levelExpr ps l)
  | .max l m=>.max (levelExpr ps l) (levelExpr ps m)
  | .imax l m=>.imax (levelExpr ps l) (levelExpr ps m)
  | .param i=>.param (ps.getD i .anonymous)
def rawExpr (ps:List Name) : VExpr→Lean.Expr
  | .bvar i=>.bvar i
  | .sort l=>.sort (levelExpr ps l)
  | .const n ls=>.const n (ls.map (levelExpr ps))
  | .app f a=>.app (rawExpr ps f) (rawExpr ps a)
  | .lam A b=>.lam .anonymous (rawExpr ps A) (rawExpr ps b) .default
  | .forallE A b=>.forallE .anonymous (rawExpr ps A) (rawExpr ps b) .default
run_cmd do
  let e←getEnv
  for (n,c) in decls do
    let some d:=e.find? n | throwError "missing {n}"
    unless d.levelParams.length=c.uvars do throwError "wrong arity {n}"
    let raw:=rawExpr d.levelParams (erase c.type)
    let .ok true:=Kernel.isDefEq e {} raw d.type | throwError "stock type mismatch {n}"
    unless (←collectAxioms n).isEmpty do throwError "stock axiom dependency {n}"
    logInfo m!"{n} exact stock signature and zero axioms"
  unless (←collectAxioms `Eq.rec).isEmpty do throwError "Eq.rec axiom dependency"
  logInfo "Eq.rec stock group zero axioms (not used by model proof)"
#print axioms built
#print axioms ordered
end ProbeAuthority