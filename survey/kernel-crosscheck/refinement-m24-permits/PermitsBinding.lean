import PermitsSound
import PeanisRules
import RulesStock
open Lean Lean4Lean PermitsModel PermitsAuthority CompactDependent
namespace PermitsBinding

def sigRows : List (Name × VConstant) :=
  [(`Nat,⟨0,type0⟩),(`Peanis.Term,⟨0,type0⟩),(`Peanis.Form,⟨0,type0⟩),
   (`Peanis.Theory,⟨0,type0⟩),(`Bool,⟨0,type0⟩),
   (`Nat.zero,⟨0,N⟩),(`Nat.succ,⟨0,arr N N⟩),
   (`Peanis.Term.var,⟨0,arr N T⟩),(`Peanis.Term.zero,⟨0,T⟩),
   (`Peanis.Term.succ,⟨0,arr T T⟩),
   (`Peanis.Term.add,⟨0,arr T (arr T T)⟩),(`Peanis.Term.mul,⟨0,arr T (arr T T)⟩),
   (`Peanis.Form.bot,⟨0,F⟩),(`Peanis.Form.eq,⟨0,arr T (arr T F)⟩),
   (`Peanis.Form.mem,⟨0,arr T (arr N F)⟩),
   (`Peanis.Form.imp,⟨0,arr F (arr F F)⟩),
   (`Peanis.Form.allN,⟨0,arr F F⟩),(`Peanis.Form.allS,⟨0,arr F F⟩),
   (`Peanis.Theory.pa,⟨0,Th⟩),(`Bool.true,⟨0,B⟩),(`Bool.false,⟨0,B⟩),
   (`Bool.and,⟨0,arr B (arr B B)⟩),
   (`Peanis.Form.firstOrder,⟨0,arr F B⟩),(`Peanis.Theory.permits,⟨0,arr Th (arr F B)⟩)]

def levelExpr : VLevel → Lean.Level
  | .zero => .zero
  | .succ u => .succ (levelExpr u)
  | .max a b => .max (levelExpr a) (levelExpr b)
  | .imax a b => .imax (levelExpr a) (levelExpr b)
  | .param i => .param (Name.num .anonymous i)

def rawExpr : VExpr → Expr
  | .bvar i=>.bvar i
  | .sort u=>.sort (levelExpr u)
  | .const n ls=>.const n (ls.map levelExpr)
  | .app a b=>.app (rawExpr a) (rawExpr b)
  | .lam a b=>.lam .anonymous (rawExpr a) (rawExpr b) .default
  | .forallE a b=>.forallE .anonymous (rawExpr a) (rawExpr b) .default

run_cmd do
  let env ← getEnv
  for (n,ci) in sigRows do
    let some d := env.find? n | throwError "missing actual signature {n}"
    let ty := rawExpr ci.type
    let .ok _ := Kernel.check env {} ty | throwError "ill typed signature {n}"
    let .ok true := Kernel.isDefEq env {} ty d.type | throwError "actual type mismatch {n}"
    unless d.levelParams.length==ci.uvars && (← collectAxioms n).isEmpty do throwError "bad dependencies {n}"
  logInfo m!"{sigRows.length} exact stock signatures matched, zero axioms"
  for (n,eq) in finiteRules do
    let some d := env.find? n | throwError "missing actual rule {n}"
    unless d.levelParams.length==eq.uvars do throwError "level params {n}"
    let #[t,l,r] := d.type.getAppArgs | throwError "rule shape {n}"
    let t' := rawExpr eq.type
    let l' := rawExpr eq.lhs
    let r' := rawExpr eq.rhs
    let .ok lt := Kernel.check env {} l' | throwError "lhs type {n}"
    let .ok rt := Kernel.check env {} r' | throwError "rhs type {n}"
    for (a,b) in [(t,t'),(l,l'),(r,r'),(lt,t'),(rt,t'),(l',r')] do
      let .ok true := Kernel.isDefEq env {} a b | throwError "exact finite rule mismatch {n}"
    unless (← collectAxioms n).isEmpty do throwError "axiom dependency {n}"
    logInfo m!"{n}: exact typed stock reflexivity rule bound, zero axioms"

end PermitsBinding