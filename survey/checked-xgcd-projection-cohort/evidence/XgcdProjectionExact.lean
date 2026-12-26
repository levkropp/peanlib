import XgcdTraceHost
import XgcdProjectionFormal
namespace Peanlib.XgcdProjectionExact
open Peanlib.XgcdTrace Peanlib.ScopeListSum
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
/-- All three scalar computations are independently admitted as valid full traces.
    PA projection agreement identifies their actual signed coefficient coordinates. -/
theorem exact_val (x y:Nat) : Nat.xgcd x y=(Nat.gcdA x y,Nat.gcdB x y) := by
  let a:=initial x 1 0 y 0 1
  let oX:=runState a
  let oA:=runState a
  let oB:=runState a
  have agX:out oX=Nat.xgcdAux x 1 0 y 0 1:=initialAgree x 1 0 y 0 1
  have agA:out oA=Nat.xgcdAux x 1 0 y 0 1:=initialAgree x 1 0 y 0 1
  have agB:out oB=Nat.xgcdAux x 1 0 y 0 1:=initialAgree x 1 0 y 0 1
  apply Decidable.byContradiction
  intro deny
  apply Replay.exportedNegative
  intro app rest;apply rest
  intro I rest;apply rest
  intro T rest;apply rest
  intro S rest;apply rest
  intro B rest;apply rest
  intro Z rest;apply rest
  intro E rest;apply rest
  intro F U
  have trX:TracePA (code a) (code oX):=traceRun T B S E a
  have trA:TracePA (code a) (code oA):=traceRun T B S E a
  have trB:TracePA (code a) (code oB):=traceRun T B S E a
  have h:=Peanlib.XgcdProjectionFormal.exportedNegative (code a) oX.r oX.sp oX.sn oX.tp oX.tn oX.b oX.up oX.un oX.vp oX.vn oA.r oA.sp oA.sn oA.tp oA.tn oA.b oA.up oA.un oA.vp oA.vn oB.r oB.sp oB.sn oB.tp oB.tn oB.b oB.up oB.un oB.vp oB.vn trX trA trB
  apply h
  intro hup rest;apply rest
  intro hun rest;apply rest
  intro hvp hvn
  have ea:diff oX.up oX.un=diff oA.up oA.un := (congrArg (fun z=>diff z oX.un) hup).trans (congrArg (diff oA.up) hun)
  have eb:diff oX.vp oX.vn=diff oB.vp oB.vn := (congrArg (fun z=>diff z oX.vn) hvp).trans (congrArg (diff oB.vp) hvn)
  have ep:(out oX).2=((out oA).2.1,(out oB).2.2) :=
    (congrArg (fun z=>(z,diff oX.vp oX.vn)) ea).trans (congrArg (fun z=>(diff oA.up oA.un,z)) eb)
  exact deny (calc
    Nat.xgcd x y = (out oX).2 := congrArg Prod.snd agX.symm
    _ = ((out oA).2.1,(out oB).2.2) := ep
    _ = (Nat.gcdA x y,Nat.gcdB x y) := (congrArg (fun z=>(z,(out oB).2.2)) (congrArg (fun z:Nat×Int×Int=>z.2.1) agA)).trans (congrArg (fun z=>(Nat.gcdA x y,z)) (congrArg (fun z:Nat×Int×Int=>z.2.2) agB)))
end Peanlib.XgcdProjectionExact
#print axioms Peanlib.XgcdProjectionExact.exact_val
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let source:=`Nat.xgcd_val
  let proof:=`Peanlib.XgcdProjectionExact.exact_val
  let some (.thmInfo raw):=env.find? source | throwError "source missing"
  let some (.thmInfo clean):=env.find? proof | throwError "saved missing"
  let .ok true:=Kernel.isDefEq env {} raw.type clean.type | throwError "original full type mismatch"
  unless (←collectAxioms proof).isEmpty do throwError "saved theorem axioms"
  let mut deps:Array Name:=#[]
  for c in raw.type.getUsedConstants do
    for a in ←collectAxioms c do
      unless deps.contains a do deps:=deps.push a
  logInfo m!"EXACT_OK {source} {proof} RAW_DEPS {deps}"
