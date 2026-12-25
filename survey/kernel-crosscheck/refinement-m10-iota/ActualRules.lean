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
  let C := baseEnv env
  let some c := env.find? ``StockRules.boolTrue | throwError "missing rule"
  let some r := ruleFrom c | throwError "rule syntax"
  let rs := [r]
  let some q := instantiateRule C rs 0 [] r (by simp [rs]) [.succ .zero] | throwError "initial"
  let bool := RExpr.const ``Bool []
  let f := RExpr.const ``Bool.false []
  let t := RExpr.const ``Bool.true []
  let m := RExpr.lam bool bool
  let args := [m,f,t]
  let mut q := q
  for a in args do
    match specializeBeta C rs 0 [] q a with
    | none =>
      logInfo m!"specialization failed: arg {showR a}, type {showR q.type}"
      break
    | some next =>
      logInfo m!"specialized argument {showR a}"
      q := next
  logInfo m!"final lhs {showR q.lhs}"
  logInfo m!"final rhs {showR q.rhs}"
  logInfo m!"final type {showR q.type}"
  let some typed := convertRuleType C rs 0 [] q bool | throwError "motive conversion failed"
  logInfo m!"verified Bool.rec equation at type {showR typed.type}"
  let some c := env.find? ``StockRules.decideTrue | throwError "missing rule"
  let some r := ruleFrom c | throwError "rule syntax"
  let rs := [r]
  let some d0 := instantiateRule C rs 0 [] r (by simp [rs]) [.succ .zero] | throwError "initial"
  let prop := RExpr.const ``True []
  let decidable := RExpr.app (.const ``Decidable []) prop
  let notP := RExpr.app (.const ``Not []) prop
  let m := RExpr.lam decidable bool
  let args := [prop,m,.lam notP f,.lam prop t,.const ``True.intro []]
  let mut d := d0
  for a in args do
    match specializeBeta C rs 0 [] d a with
    | none =>
      logInfo m!"Decidable specialization failed: arg {showR a}, type {showR d.type}"
      break
    | some next =>
      logInfo m!"Decidable specialized argument {showR a}"
      d := next
  logInfo m!"Decidable final lhs {showR d.lhs}"
  logInfo m!"Decidable final rhs {showR d.rhs}"
  logInfo m!"Decidable final type {showR d.type}"
  let some typed := convertRuleType C rs 0 [] d bool | throwError "Decidable motive type"
  let some step := reduceRhs C rs 0 [] typed | throwError "Decidable beta"
  let candidate := d.lhs
  let some witness := useExact C rs 0 [] step candidate bool | throwError "candidate mismatch"
  logInfo m!"verified Decidable.rec equation at type Bool: {showR witness.next}"
  logInfo m!"reject wrong candidate: {(useExact C rs 0 [] step f bool).isNone}"
  let de := RExpr.app (.app (.const ``Decidable.decide []) prop)
    (.app (.app (.const ``Decidable.isTrue []) prop) (.const ``True.intro []))
  let mut e := de
  for _ in [:12] do
    logInfo m!"decide reduction head: {(showR e).take 850}"
    match headStep C 0 [] e bool with
    | some p => e := p.next
    | none => break
  logInfo m!"head residual is specialized iota candidate: {e == candidate}"
  let some c := env.find? ``StockRules.decideIsTrue | throwError "missing actual decide"
  let some r := ruleFrom c | throwError "rule syntax"
  let rs := [r]
  let some hit := matchRule C rs 0 [] r (by simp [rs]) [] de bool | throwError "automatic decide rule failed"
  logInfo m!"automatically matched full Decidable.decide expression: {showR hit.next}"
  logInfo m!"wrong candidate rejected: {(matchRule C rs 0 [] r (by simp [rs]) [] f bool).isNone}"