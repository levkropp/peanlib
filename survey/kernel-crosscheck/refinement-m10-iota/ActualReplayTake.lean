import RulesStock
import CompactNat
import Iota
open Lean Lean4Lean RestrictedDependent CompactDependent
def levelFrom (params : List Name) : Lean.Level → Option VLevel
  | .zero => some .zero
  | .succ a => return .succ (← levelFrom params a)
  | .max a b => return .max (← levelFrom params a) (← levelFrom params b)
  | .imax a b => return .imax (← levelFrom params a) (← levelFrom params b)
  | .param n => return .param (← params.findIdx? (· == n))
  | .mvar _ => none

def fromExprR (params : List Name) : Lean.Expr → Option RExpr
  | .bvar i => some (.bvar i)
  | .sort l => return .sort (← levelFrom params l)
  | .const n ls => return .const n (← ls.mapM (levelFrom params))
  | .app a b => return .app (← fromExprR params a) (← fromExprR params b)
  | .lam _ a b _ => return .lam (← fromExprR params a) (← fromExprR params b)
  | .forallE _ a b _ => return .pi (← fromExprR params a) (← fromExprR params b)
  | .lit (.natVal n) => some (.nat n)
  | _ => none

def fromConstantR (c : ConstantInfo) : Option RConstant := do
  return ⟨c.levelParams.length, ← fromExprR c.levelParams c.type⟩


open TypedConversion
def fromDefinition (c : ConstantInfo) : Option RDef := do
  let .defnInfo d := c | none
  return ⟨d.levelParams.length, ← fromExprR d.levelParams d.type, ← fromExprR d.levelParams d.value⟩
def diagEnv (env : Environment) : CheckEnv :=
  ⟨fun n => (env.find? n).bind fromConstantR,fun n => (env.find? n).bind fromDefinition⟩

def isReceipt (n : Name) : Bool := Name.isPrefixOf `Replay (privateToUserName n)

def baseEnv (env : Environment) : CheckEnv :=
  ⟨fun n => if isReceipt n then none else (env.find? n).bind fromConstantR,
    fun n => if isReceipt n then none else (env.find? n).bind fromDefinition⟩

def fromDeclBody (c : ConstantInfo) : Option RDef := do
  let v ← c.value? true
  return ⟨c.levelParams.length, ← fromExprR c.levelParams c.type, ← fromExprR c.levelParams v⟩

def showLevel : VLevel → String
  | .zero => "0"
  | .param i => s!"u{i}"
  | .succ l => s!"(s {showLevel l})"
  | .max a b => s!"(max {showLevel a} {showLevel b})"
  | .imax a b => s!"(imax {showLevel a} {showLevel b})"
def showR : RExpr → String
  | .nat n => s!"#{n}"
  | .bvar i => s!"@{i}"
  | .sort l => s!"Sort {showLevel l}"
  | .const n us => s!"{n}[{String.intercalate "," (us.map showLevel)}]"
  | .app f a => s!"({showR f} {showR a})"
  | .lam a b => s!"(fun:{showR a} => {showR b})"
  | .pi a b => s!"(Pi:{showR a} => {showR b})"

partial def traceC (C : CheckEnv) (u : Nat) (g : List RExpr) (e : RExpr) : String := Id.run do
  if (inferC C u g 1024 e).isSome then return "ok"
  match e with
  | .app f a =>
    let some hf := inferC C u g 1024 f | return traceC C u g f
    let some pf := forcePi C u g 1024 f hf | return s!"head non-Pi: {(showR hf.type).take 1200}"
    let A := pf.domain
    let some ha := inferC C u g 1024 a | return traceC C u g a
    if (convertArgument C u g 1024 a A ha).isNone then
      return s!"failed argument conversion: expected {(showR A).take 1600}; actual {(showR ha.type).take 1600}; arg {(showR a).take 500}"
    return "unknown application failure"
  | .lam A b =>
    if (inferC C u g 1024 A).isNone then return traceC C u g A
    return traceC C u (A::g) b
  | .pi A B =>
    if (inferC C u g 1024 A).isNone then return traceC C u g A
    return traceC C u (A::g) B
  | _ => return s!"failed leaf {(showR e).take 1000}"

open TypedIota
def ruleFrom (ci : ConstantInfo) : Option Rule := do
  let .const n _ := ci.type.getAppFn | none
  if n != ``Eq then none else do
    let #[t,l,r] := ci.type.getAppArgs | none
    return ⟨ci.levelParams.length,← fromExprR ci.levelParams t,
      ← fromExprR ci.levelParams l,← fromExprR ci.levelParams r⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut C := baseEnv env
  for n in [``Replay.target,``Replay.certificate,``Replay.part0] do
    let some c := env.find? n | throwError "missing definition"
    let some defn := fromDeclBody c | throwError "syntax"
    let some cert := admitDefinition C 1024 n defn | throwError "definition rejected"
    C := addAdmitted C n defn cert
  let ns := [``StockRules.boolTrue,``StockRules.boolFalse,``StockRules.decideTrue,``StockRules.decideFalse,
    ``StockRules.natZero,``StockRules.natSucc,``StockRules.decideIsTrue,``StockRules.decideIsFalse,
    ``StockRules.boolAndFalse,``StockRules.boolAndTrue,``StockRules.boolOrFalse,``StockRules.boolOrTrue,
    ``StockRules.decideTrueEqTrue,``StockRules.decideTrueEqFalse,``StockRules.decideFalseEqTrue,``StockRules.decideFalseEqFalse,``StockRules.ofNatNat,``StockRules.hAddNat,``StockRules.natAddZero,``StockRules.natAddSucc,
    ``CheckerRules.scopedBot,``CheckerRules.scopedEq,``CheckerRules.scopedMem,``CheckerRules.scopedImp,``CheckerRules.scopedAllN,``CheckerRules.scopedAllS,
    ``CheckerRules.termVar,``CheckerRules.termZero,``CheckerRules.termSucc,``CheckerRules.termAdd,``CheckerRules.termMul,
    ``CheckerRules.firstImp,``CheckerRules.firstAllN,``CheckerRules.firstAllS,``CheckerRules.firstMem,``CheckerRules.firstEq,``CheckerRules.firstBot,``CheckerRules.permitsPA,
    ``CheckerRules.passedMk,``CheckerRules.restMk,``CheckerRules.ctxMk,``CheckerRules.certMk,``CheckerRules.takeZero,``CheckerRules.takeIntro]
  let rs ← ns.mapM fun n => do
    let some c := env.find? n | throwError "missing rule"
    let some r := ruleFrom c | throwError "rule unsupported"
    pure r
  let bool := RExpr.const ``Bool []
  let t := RExpr.const ``Bool.true []
  let tested := [
    ("goalOk", RExpr.app (.app (.const ``Peanis.ReplayBlock.allowed []) (.const ``Peanis.Theory.pa [])) (.const ``Replay.target [])),
    ("part0", RExpr.app (.const ``Peanis.ReplayBlock.Block.passed []) (.const ``Replay.part0 []))]
  for (label,v) in tested.drop 1 do
    let p := RExpr.app (.app (.app (.const ``Eq [.succ .zero]) bool) v) t
    let d := RExpr.app (.app (.const ``instDecidableEqBool []) v) t
    let e := RExpr.app (.app (.const ``Decidable.decide []) p) d
    let mut rem := v
    let start ← IO.monoMsNow
    for k in [:12] do
      if k < 12 then logInfo m!"{label} step {k}: {(showR rem).take 400}"
      match reduceOne C rs 0 [] 1024 rem bool with
      | none => logInfo m!"no typed step {k}: {(showR rem).take 700}"; break
      | some q => rem := q.next
    let stop ← IO.monoMsNow
    logInfo m!"{label} reduced to true = {rem == t}; elapsed {stop-start}ms"