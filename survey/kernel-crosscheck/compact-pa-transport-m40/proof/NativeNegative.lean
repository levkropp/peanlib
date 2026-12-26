import TransportGate
import FirstTaskR
import FirstPlanR
import SecondTaskR
open Lean Elab Command WholeSource Peanis
namespace NativeNegative
set_option maxRecDepth 32768
set_option maxHeartbeats 1000000

def identity (i : Nat) : Frame := ⟨i,0,.E,1,1,1,0,[],"identity",none,0,[]⟩
-- Explicit 16-bit slot collision: IDs differ by 65536. No publication
-- may overwrite an occupied slot even though the exact raw ID differs.
theorem collisionRejected : (FrameTrie.fold 70000 [identity 1,identity 65537] .empty).isNone=true := rfl
theorem duplicateRejected : (FrameTrie.fold 10 [identity 1,identity 1] .empty).isNone=true := rfl
#print axioms collisionRejected
#print axioms duplicateRejected

def firstWire := "f16f04dd820dce83c3c5e7d223bd5119b8b94a648245aa4799a9fbed67e30a12"
def firstTrace := "ff944f849fe1b6737cf89d78e301997449660ce78a2c9ea5cafc9ebef7b9d01d"
def secondWire := "37afe31271470843cd1dbfaf34b373659df4ab8fd5d59d7537ab75a05aa0df4a"
def secondTrace := "0a0fd18ef6acb2af037fe6d486575e1150bf22d58ca41772fb69a0ccb570f076"
run_cmd do
 let raw ← IO.FS.readFile "FirstTransport.compact.json"
 let .ok d := CompactTransport.decodePinned firstWire firstTrace raw | throwError "first decode"
 let n := "GenuineReceipt.directProof".toName
 unless TrieBoundPA.nativeGate d n FirstTask.formula do throwError "actual first gate must pass"
 if TrieBoundPA.nativeGate d "Unrelated.directProof".toName FirstTask.formula then throwError "wrong target name accepted"
 if TrieBoundPA.nativeGate d n .bot then throwError "wrong formula accepted"
 let t := {d.target with typeExpr:=d.target.valueExpr}
 if TrieBoundPA.nativeGate {d with target:=t} n FirstTask.formula then throwError "misbound source header accepted"
 let v := {d.target with valueVal:=d.target.typeVal}
 if TrieBoundPA.nativeGate {d with target:=v} n FirstTask.formula then throwError "misbound value root accepted"
 let some f := d.frames.head? | throwError "missing frames"
 unless (FrameTrie.run (f::d.frames)).isNone do throwError "actual duplicate frame accepted"
 let some row := FirstPlan.rows.head? | throwError "missing hint rows"
 unless (CompactPA.verified FirstTask.formula (row::FirstPlan.rows) FirstPlan.root).isNone do throwError "actual duplicate hint accepted"
 logInfo "actual first wrong name/formula/header/value, duplicate frame/hint all rejected"
run_cmd do
 let raw ← IO.FS.readFile "SecondTransport.compact.json"
 let .ok d := CompactTransport.decodePinned secondWire secondTrace raw | throwError "second decode"
 let mut found : Option Nat := none
 let mut mutated : Option (List Frame) := none
 for (f,i) in d.frames.zipIdx do
   if found.isNone && ClosedEnvelope.failed f then found:=some f.id
   else if f.marker=="memo" && f.mode==.E && f.result==1 then
     if let some failId := found then
       mutated:=some (d.frames.set i {f with memo:=some failId})
       break
 let some fs := mutated | throwError "no actual earlier failed native probe followed by memo"
 unless (FrameTrie.run fs).isNone do throwError "actual failed probe reused as memo accepted"
 logInfo "actual earlier failed native probe cannot witness a later memo; rejected"
end NativeNegative
