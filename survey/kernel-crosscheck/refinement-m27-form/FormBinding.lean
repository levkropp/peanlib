import FormSound
import FormRules
import SubBinding
open Lean Lean4Lean PermitsModel SubModel FormModel FormAuthority
namespace FormBinding
def sigRows : List (Name×VConstant) := [
  (`Peanis.Form,⟨0,type0⟩),
  (`Peanis.Form.bot,⟨0,F⟩),
  (`Peanis.Form.eq,⟨0,(arr T (arr T F))⟩),
  (`Peanis.Form.mem,⟨0,(arr T (arr N F))⟩),
  (`Peanis.Form.imp,⟨0,(arr F (arr F F))⟩),
  (`Peanis.Form.allN,⟨0,(arr F F)⟩),
  (`Peanis.Form.allS,⟨0,(arr F F)⟩),
  (`Peanis.Sub.set,⟨0,(arr S (arr N N))⟩),
  (`Peanis.Form.sub,⟨0,(arr S (arr F F))⟩),
  (`Peanis.Form.atN,⟨0,(arr F (arr T F))⟩),
  (`Peanis.Form.neg,⟨0,(arr F F)⟩)
]
run_cmd do
  let env ← getEnv
  for (n,ci) in sigRows do
    let some d := env.find? n | throwError "missing stock signature {n}"
    unless d.levelParams.length==ci.uvars do throwError "level params {n}"
    let t:=SubBinding.rawExpr d.levelParams ci.type
    let .ok _ := Kernel.check env {} t | throwError "model ill typed {n}"
    let .ok true := Kernel.isDefEq env {} t d.type | throwError "signature mismatch {n}"
    unless (← collectAxioms n).isEmpty do throwError "signature axioms {n}"
  logInfo m!"{sigRows.length} exact stock signature declarations bound zero axioms"
  for (n,eq) in finiteRules do
    let some d := env.find? n | throwError "missing stock rule {n}"
    let #[ty,lhs,rhs] := d.type.getAppArgs | throwError "rule shape {n}"
    unless d.levelParams.length==eq.uvars do throwError "rule params {n}"
    let t:=SubBinding.rawExpr d.levelParams eq.type
    let l:=SubBinding.rawExpr d.levelParams eq.lhs
    let r:=SubBinding.rawExpr d.levelParams eq.rhs
    let .ok lt := Kernel.check env {} l | throwError "lhs type {n}"
    let .ok rt := Kernel.check env {} r | throwError "rhs type {n}"
    for (a,b) in [(ty,t),(lhs,l),(rhs,r),(lt,t),(rt,t),(l,r)] do
      let .ok true := Kernel.isDefEq env {} a b | throwError "raw/model mismatch {n}"
    unless (← collectAxioms n).isEmpty do throwError "rule axioms {n}"
    logInfo m!"{n}: exact stock rule bound zero axioms"
end FormBinding