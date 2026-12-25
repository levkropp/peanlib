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

def isReceipt (n : Name) : Bool := Name.isPrefixOf `Replay (privateToUserName n)

def baseEnv (env : Environment) : CheckEnv :=
  ⟨fun n => if isReceipt n then none else (env.find? n).bind fromConstantR,
    fun n => if isReceipt n then none else (env.find? n).bind fromDefinition⟩

def fromDeclBody (c : ConstantInfo) : Option RDef := do
  let v ← c.value? true
  return ⟨c.levelParams.length, ← fromExprR c.levelParams c.type, ← fromExprR c.levelParams v⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut C := baseEnv env
  let init ← IO.monoMsNow
  for n in [``Replay.target,``Replay.certificate,``Replay.goalOk._proof_1,``Replay.goalOk,
      ``Replay.part0,``Replay.result0._proof_1,``Replay.result0,
      ``Replay.part1,``Replay.result1._proof_1,``Replay.result1,
      ``Replay.part2,``Replay.result2._proof_1,``Replay.result2,
      ``Replay.part3,``Replay.result3._proof_1,``Replay.result3,
      ``Replay.part4,``Replay.result4._proof_1,``Replay.result4,
      ``Replay.part5,``Replay.result5._proof_1,``Replay.result5,
      ``Replay.part6,``Replay.result6._proof_1,``Replay.result6,
      ``Replay.part7,``Replay.result7._proof_1,``Replay.result7,
      ``Replay.part8,``Replay.result8._proof_1,``Replay.result8,
      ``Replay.bodyOk._proof_1,``Replay.bodyOk,``Replay.verified] do
    let start ← IO.monoMsNow
    let some c := env.find? n | logInfo m!"missing {n}"; continue
    let some d := fromDeclBody c | logInfo m!"{n}: unsupported syntax"; continue
    if c.isTheorem then
      match admitTheorem C 1024 n d with
      | some a =>
        C := addThm C n d a
        logInfo m!"{n}: admitted theorem {(← IO.monoMsNow)-start} ms"
      | none => logInfo m!"{n}: theorem NOT admitted {(← IO.monoMsNow)-start} ms"
    else
      match admitDefinition C 1024 n d with
      | some a =>
        C := addAdmitted C n d a
        logInfo m!"{n}: admitted definition {(← IO.monoMsNow)-start} ms"
      | none => logInfo m!"{n}: definition NOT admitted {(← IO.monoMsNow)-start} ms"
  logInfo m!"total diagnostic ms {(← IO.monoMsNow)-init}"