import RecursorRules
open Lean
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def closeLike : Nat → Expr → Expr → Option Expr
  | 0,_,body => some body
  | n+1,.lam x a b bi,body => do return .lam x a (← closeLike n b body) bi
  | _,_,_ => none

def countLam : Expr → Nat
  | .lam _ _ b _ => countLam b + 1
  | _ => 0

def rawLhs (recName : Name) (rec : RecursorVal) (rule : RecursorRule)
    (ctor : ConstructorVal) (rawRhs : Expr) (levels : List Level) : Option Expr := do
  if rec.numIndices != 0 then none else do
    let first := rec.numParams+rec.numMotives+rec.numMinors
    let total := first+rule.nfields
    if countLam rawRhs != total then none else do
      let recParams := rec.toConstantVal.levelParams
      let ctorLs ← ctor.toConstantVal.levelParams.mapM fun p => do
        let ix ← recParams.findIdx? (· == p)
        levels[ix]?
      let pre := (List.range first).map fun i => Expr.bvar (total-1-i)
      let params := pre.take rec.numParams
      let fields := (List.range rule.nfields).map fun i => Expr.bvar (rule.nfields-1-i)
      let major := mkAppN (.const rule.ctor ctorLs) (params++fields).toArray
      let lhs := mkAppN (.const recName levels) (pre++[major]).toArray
      closeLike total rawRhs lhs

run_cmd do
  let env ← getEnv
  for (r,c,n) in [(``Peanis.Term.rec,``Peanis.Term.var,``ActualRules.termVar),(``Peanis.Term.rec,``Peanis.Term.zero,``ActualRules.termZero),(``Peanis.Term.rec,``Peanis.Term.succ,``ActualRules.termSucc),(``Peanis.Term.rec,``Peanis.Term.add,``ActualRules.termAdd),(``Peanis.Term.rec,``Peanis.Term.mul,``ActualRules.termMul),(``Peanis.Form.rec,``Peanis.Form.bot,``ActualRules.formBot),(``Peanis.Form.rec,``Peanis.Form.eq,``ActualRules.formEq),(``Peanis.Form.rec,``Peanis.Form.mem,``ActualRules.formMem),(``Peanis.Form.rec,``Peanis.Form.imp,``ActualRules.formImp),(``Peanis.Form.rec,``Peanis.Form.allN,``ActualRules.formAllN),(``Peanis.Form.rec,``Peanis.Form.allS,``ActualRules.formAllS),(``List.rec,``List.nil,``ActualRules.listNil),(``List.rec,``List.cons,``ActualRules.listCons),(``Nat.rec,``Nat.zero,``ActualRules.natZero),(``Nat.rec,``Nat.succ,``ActualRules.natSucc)] do
    let some (.recInfo rec) := env.find? r | throwError "recursor missing"
    let some rule := rec.rules.find? (·.ctor == c) | throwError "rule missing"
    let some ci := env.find? n | throwError "closed rfl rule missing"
    if rec.k || rec.isUnsafe then throwError "not ordinary safe recursor"
    unless rec.toConstantVal.levelParams.length == ci.levelParams.length do throwError "parameter mismatch"
    let #[ty,lhs,rhs] := ci.type.getAppArgs | throwError "expected Eq rule"
    let body := rule.rhs.instantiateLevelParams rec.toConstantVal.levelParams (ci.levelParams.map Level.param)
    let .ok inf := Kernel.check env {} body | throwError "raw RHS rejected"
    let .ok true := Kernel.isDefEq env {} inf ty | throwError "raw RHS type mismatch {r}/{c}"
    let .ok true := Kernel.isDefEq env {} body rhs | throwError "raw RHS equality failed {r}/{c}"
    let some (.ctorInfo ctor) := env.find? c | throwError "ctor metadata unavailable"
    unless ctor.numParams == rec.numParams && ctor.numFields == rule.nfields do throwError "constructor arity mismatch"
    let some selectedLhs := rawLhs r rec rule ctor body (ci.levelParams.map Level.param)
      | throwError "could not assemble exact source LHS"
    let .ok lhsTy := Kernel.check env {} selectedLhs | throwError "raw assembled LHS rejected"
    let .ok true := Kernel.isDefEq env {} lhsTy ty | throwError "assembled LHS type mismatch"
    let .ok true := Kernel.isDefEq env {} selectedLhs lhs | throwError "assembled LHS mismatch"
    unless (← collectAxioms n).isEmpty do throwError "rule has axioms"
    logInfo m!"{r}/{c}: params={rec.numParams}, motives={rec.numMotives}, minors={rec.numMinors}, indices={rec.numIndices}, fields={rule.nfields}; exact source-assembled LHS + raw RHS + types matched stock rfl rule"
