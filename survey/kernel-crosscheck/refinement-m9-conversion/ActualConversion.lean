import Replay
import CompactNat
import Conversion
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let C := diagEnv env
  let one := VLevel.succ .zero
  let two := VLevel.succ one
  let actual := RExpr.sort one
  let expected := RExpr.app (.const ``outParam [two]) actual
  logInfo m!"outParam delta/beta proof-producing conversion: {(conv C 0 [] 30 actual expected (.sort two)).isSome}"
  for n in [``Replay.part0,``Replay.part1,``Replay.certificate] do
    let some d := C.defs n | logInfo m!"{n}: unsupported definition syntax"; continue
    let ht := inferR C.sig d.uvars [] d.type
    let hv := inferR C.sig d.uvars [] d.body
    logInfo m!"{n}: structural type={ht.isSome}, value={hv.isSome}, exact body type={(hv == some d.type)}"