import RecursorRules
import CompactNat
import OrdinaryStep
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

open SleanIota

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let C := baseEnv env
  let term := RExpr.const ``Peanis.Term []
  let nat := RExpr.const ``Nat []
  let np := RExpr.pi nat nat
  let m := RExpr.lam term np
  let id := RExpr.lam nat (.bvar 0)
  let var := RExpr.lam nat id
  let succ := RExpr.lam term (.lam np id)
  let two := RExpr.lam term (.lam term (.lam np (.lam np id)))
  let pre := [m,var,id,succ,two,two]
  let zero := RExpr.const ``Peanis.Term.zero []
  let majorSucc := RExpr.app (.const ``Peanis.Term.succ []) zero
  let extra := [RExpr.nat 3]
  let levels := [VLevel.succ .zero]
  let some (.recInfo rec) := env.find? ``Peanis.Term.rec | throwError "missing recursor"
  let rsMeta := rec.rules.zipIdx.map fun (rr,i) =>
    (⟨i,rr.nfields,i⟩ : SleanIota.Rule)
  let rmeta : RecMeta := ⟨rec.numParams,rec.numMotives,rec.numMinors,rec.numIndices,rec.toConstantVal.levelParams.length⟩
  for (wrapper,ctor,major,fields) in [
      (``ActualRules.termZero,``Peanis.Term.zero,zero,([] : List RExpr)),
      (``ActualRules.termSucc,``Peanis.Term.succ,majorSucc,[zero])] do
    let some c := env.find? wrapper | throwError "missing wrapper"
    let some rule := ruleFrom c | throwError "wrapper syntax"
    let rs := [rule]
    let some ri := rec.rules.findIdx? (·.ctor == ctor) | throwError "ctor missing"
    let some rr := rec.rules[ri]? | throwError "rhs missing"
    let some rawRhs := fromExprR rec.toConstantVal.levelParams rr.rhs | throwError "raw RHS syntax"
    let actualRhs := instL levels rawRhs
    let candidate := apps (.const ``Peanis.Term.rec levels) (pre++[major]++extra)
    let some source := reduceArgs rmeta rsMeta (pre++[major]++extra)
        (.ctor ri fields) levels.length true | throwError "actual source assembly failed"
    let sourceResult := apps actualRhs source.arguments
    logInfo m!"{wrapper} raw RHS exact after alpha+universe projector: {actualRhs == instL levels rule.rhs}; argument count {source.arguments.length}"
    let t0 ← IO.monoMsNow
    let hit := actualIota C rs 0 [] rule (by simp [rs]) levels source.arguments candidate sourceResult nat
    let t1 ← IO.monoMsNow
    logInfo m!"actual source-assembled raw iota equality for {wrapper} with extra application: {hit.isSome}, ms {t1-t0}"
    if hit.isNone then
      let some initial := instantiateRule C rs 0 [] rule (by simp [rs]) levels | throwError "initial equation refused"
      let raw := rawApps C rs 0 [] initial source.arguments
      logInfo m!"raw dependent application result: {raw.isSome}"
      if let some q := raw then
        logInfo m!"source type {(showR q.type).take 800}; candidate {(showR candidate).take 800}"
  -- Form.rec two recursive fields, List.rec parameter prefix, and Nat
  -- native compact predecessor are exact source metadata instances.
  let form := RExpr.const ``Peanis.Form []
  let bot := RExpr.const ``Peanis.Form.bot []
  let mp := RExpr.lam form np
  let eq := RExpr.lam term (.lam term id)
  let mem := RExpr.lam term (.lam nat id)
  let imp := RExpr.lam form (.lam form (.lam np (.lam np id)))
  let all := RExpr.lam form (.lam np id)
  let pf := [mp,id,eq,mem,imp,all,all]
  let formMajor := RExpr.app (.app (.const ``Peanis.Form.imp []) bot) bot
  let listNat := RExpr.app (.const ``List [.zero]) nat
  let ml := RExpr.lam listNat np
  let nil := RExpr.app (.const ``List.nil [.zero]) nat
  let cons := RExpr.lam nat (.lam listNat (.lam np id))
  let listMajor := RExpr.app (.app (.app (.const ``List.cons [.zero]) nat) (.nat 7)) nil
  let pn := [RExpr.lam nat np,id,RExpr.lam nat (.lam np id)]
  for (recName,wrapper,ctor,pre,major,ctorArgs,levels,literal) in [
      (``Peanis.Form.rec,``ActualRules.formImp,``Peanis.Form.imp,pf,formMajor,[bot,bot],[VLevel.succ .zero],false),
      (``List.rec,``ActualRules.listCons,``List.cons,[nat,ml,id,cons],listMajor,[nat,.nat 7,nil],[VLevel.succ .zero,.zero],false),
      (``Nat.rec,``ActualRules.natSucc,``Nat.succ,pn,.nat 24,([.nat 23] : List RExpr),[VLevel.succ .zero],true)] do
    let some (.recInfo rec) := env.find? recName | throwError "recursor missing"
    let some c := env.find? wrapper | throwError "wrapper missing"
    let some rule := ruleFrom c | throwError "wrapper syntax"
    let rs := [rule]
    let some ri := rec.rules.findIdx? (·.ctor == ctor) | throwError "ctor missing"
    let some rr := rec.rules[ri]? | throwError "rhs missing"
    let some rawRhs := fromExprR rec.toConstantVal.levelParams rr.rhs | throwError "raw RHS syntax"
    let actualRhs := instL levels rawRhs
    let rsMeta := rec.rules.zipIdx.map fun (rr,i) => (⟨i,rr.nfields,i⟩ : SleanIota.Rule)
    let rmeta : RecMeta := ⟨rec.numParams,rec.numMotives,rec.numMinors,rec.numIndices,rec.toConstantVal.levelParams.length⟩
    let view := if literal then MajorView.natSucc ri (.nat 23 : RExpr) else .ctor ri ctorArgs
    let some source := reduceArgs rmeta rsMeta (pre++[major]++extra) view levels.length true | throwError "source assembly"
    let candidate := apps (.const recName levels) (pre++[major]++extra)
    let sourceResult := apps actualRhs source.arguments
    let t0 ← IO.monoMsNow
    let hit := actualIota C rs 0 [] rule (by simp [rs]) levels source.arguments candidate sourceResult nat
    let t1 ← IO.monoMsNow
    logInfo m!"{wrapper} actual raw RHS exact={actualRhs == instL levels rule.rhs}; source args={source.arguments.length}; typed actual raw reduction={hit.isSome}; ms={t1-t0}"
  -- Whole source model call with every actual Term.rec rule bound, rather
  -- than preselecting one wrapper. Source rule_index determines the rule.
  let recName := ``Peanis.Term.rec
  let wrappers := [``ActualRules.termVar,``ActualRules.termZero,``ActualRules.termSucc,
                   ``ActualRules.termAdd,``ActualRules.termMul]
  let rs ← wrappers.mapM fun n => do
    let some c := env.find? n | throwError "wrapper missing"
    let some r := ruleFrom c | throwError "wrapper projection"
    pure r
  let some (.recInfo rec) := env.find? recName | throwError "missing Term.rec"
  let raw := rec.rules.zipIdx.map fun (rr,i) => (⟨i,rr.nfields,i⟩ : SleanIota.Rule)
  let table ← rs.attach.zipIdx.mapM fun (r,i) => do
    let some md := raw[i]? | throwError "metadata missing"
    pure (AuthRow.mk md r.val r.property)
  let recMeta : RecMeta := ⟨rec.numParams,rec.numMotives,rec.numMinors,rec.numIndices,rec.toConstantVal.levelParams.length⟩
  let some ri := rec.rules.findIdx? (·.ctor == ``Peanis.Term.succ) | throwError "missing ctor"
  let some rr := rec.rules[ri]? | throwError "missing rule"
  let some rhs := fromExprR rec.toConstantVal.levelParams rr.rhs | throwError "raw RHS"
  let original := apps (.const recName levels) (pre++[majorSucc]++extra)
  let result := apps (instL levels rhs) (pre++[zero]++extra)
  let hit := sourceIota C rs 0 [] recMeta table (pre++[majorSucc]++extra)
    (.ctor ri [zero]) levels true original result nat
  logInfo m!"full actual ordinary source-selection model: {hit.isSome}"
  let wrong := sourceIota C rs 0 [] recMeta table (pre++[majorSucc]++extra)
    (.ctor ri [zero]) levels true original zero nat
  logInfo m!"wrong raw result rejected: {wrong.isNone}"