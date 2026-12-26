import SecondAuthority
import SecondTraceData
import ClosedTraceVerifier
open Lean Elab Command WholeSource ClosedTraceVerifier
namespace GenericNegative

def bad (label:String) (action:CommandElabM Unit) : CommandElabM Unit := do
 let rejected←try action;pure false catch _=>pure true
 unless rejected do throwError "unexpectedly accepted {label}"
 logInfo m!"rejected {label}"

def priorFor (f:Frame) : ClosedTraceVerifier.State :=
 ⟨(SecondTraceData.frames.takeWhile (fun q=>q.id != f.id)).reverse.map (fun q=>(⟨q,[]⟩:Receipt)),[],[],0,0⟩

def cfg : Authority := ⟨`SecondReceipt.directProof,SecondAuthority.expectedType,`GenericNegative,`GenericNegative.replayed⟩

set_option maxHeartbeats 10000000 in
run_cmd do
 let d:=SecondTraceData.data
 let b←ClosedEdges.require (readback d) "exact second readback"
 bad "preexisting source target declaration" (verify {cfg with targetName:=`SecondAuthority.statement} d)
 bad "different independently authorized proposition" (exactBinding {cfg with expectedType:=.sort .zero} d b)
 bad "wrong authenticated target name" (exactBinding cfg {d with target:={d.target with name:=`Unauthorized}} b)
 bad "mutated frozen proof ExprID" (exactBinding cfg {d with target:={d.target with valueExpr:=d.target.typeExpr}} b)
 bad "mutated frozen header ExprID" (exactBinding cfg {d with target:={d.target with typeExpr:=d.target.valueExpr}} b)
 bad "mutated native final value ID" (exactBinding cfg {d with target:={d.target with valueVal:=d.target.typeVal}} b)
 let identity←ClosedEdges.require (d.frames.find? (fun f=>f.scope != 0 && f.mode==.E && f.result==1)) "actual open-scope closed identity"
 bad "genuinely open positive nonidentity" (validateScope d b {identity with marker:="core"})
 bad "changed active raw local context" (validateScope d b {identity with locals:=[]})
 let probe←ClosedEdges.require (d.frames.find? (fun f=>f.mode==.E && f.result==0)) "actual discarded failed probe"
 let st←step cfg d b (priorFor probe) probe
 unless st.types.isEmpty && st.equals.isEmpty && (st.prior.head?.map (·.proofs))==some [] do
   throwError "failed probe fabricated proof"
 logInfo "failed comparison probe produced exactly zero proof declarations"
 bad "failed probe forged as successful memo" (assertShape st {probe with id:=999999,mode:=.E,result:=1,children:=[],marker:="memo",memo:=some probe.id})
 bad "failed probe relabeled as native proof" (assertShape (priorFor probe) {probe with marker:="identity"})
 logInfo "10 generic authority/scope/probe mutations rejected; failed probe contributed no proof (11 checks)"
end GenericNegative