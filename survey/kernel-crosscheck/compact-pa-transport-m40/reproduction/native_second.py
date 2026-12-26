from pathlib import Path
import os,subprocess,time,json
R=Path(__file__).resolve().parent; T=R.parent
paths=['slean-direct-refinement-m37-generic','slean-direct-refinement-m30-closure','slean-direct-refinement-m15-iota','slean-peanis-m7-build','lean4lean-m7/.lake/build/lib/lean','lean4lean-m7/.lake/packages/batteries/.lake/build/lib/lean','peanis-stock-replay-core-m11']
env={**os.environ,'LEAN_PATH':os.pathsep.join(str(T/x) for x in paths)+os.pathsep+str(R),'LEAN_SRC_PATH':''}
def run(label,args,timeout=180,expect_success=True):
 t=time.perf_counter()
 try:p=subprocess.run(args,cwd=R,env=env,capture_output=True,timeout=timeout)
 except subprocess.TimeoutExpired:
  row={'label':label,'wall_s':time.perf_counter()-t,'timeout':True};print(json.dumps(row),flush=True);return row
 (R/(label+'.log')).write_bytes(p.stdout+p.stderr)
 row={'label':label,'wall_s':time.perf_counter()-t,'status':p.returncode}
 print(json.dumps(row),p.stdout[-350:].decode(errors='replace').encode('ascii','backslashreplace').decode(),flush=True)
 if expect_success:assert p.returncode==0,(label,p.stdout[-1200:],p.stderr[-500:])
 return row
rows=[]
for tag,target in [('Second','SecondReceipt.directProof')]:
 for source,repl in [('Task','Replay'),('Plan','CompactPAReplay'),('OriginalData','Replay')]:
  t=(R/(tag+source+'.lean')).read_text(encoding='utf8').split('\n')
  t[0]='import '+repl
  f=tag+source+'R'
  (R/(f+'.lean')).write_text('\n'.join(t),encoding='utf8')
  rows.append(run(f+'Compile',['lean','-M','2048','-o',f+'.olean',f+'.lean']))
 source=f"""import {tag}TaskR
import {tag}PlanR
import {tag}OriginalDataR
import {tag}TraceData
import BoundPA
open Lean Elab Command Peanis
namespace {tag}Bound
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

def nativeName : Name := "{target}".toName
def exactFormula : Form := {tag}Task.formula
theorem exactTarget : exactFormula = {tag}OriginalData.target := rfl
theorem exactCertificate : CompactPA.verified exactFormula {tag}Plan.rows {tag}Plan.root = some {tag}OriginalData.certificate := rfl

-- This ordinary metaprogram observes the actual restricted native gate on
-- authentic bound data. No theorem is constructed from its Boolean result.
run_cmd do
 let env ← getEnv
 unless (env.find? nativeName).isNone do throwError "original native proof present"
 let data := {tag}TraceData.data
 let t0 ← IO.monoMsNow
 let some xs := FastNativeEnvelope.run data.frames | throwError "native envelope failed"
 let t1 ← IO.monoMsNow
 let some b := ClosedTraceVerifierProved.readback data | throwError "source readback failed"
 let t2 ← IO.monoMsNow
 unless FastNativeEnvelope.rootOK xs data.frames data.target do throwError "exact roots failed"
 unless data.frames.all (BoundPA.scopeOK data b) do throwError "scope failed"
 unless BoundPA.binding b data.target nativeName (BoundPA.header exactFormula) do throwError "exact source/runtime binding failed"
 let t3 ← IO.monoMsNow
 let some _ := CompactPA.verified exactFormula {tag}Plan.rows {tag}Plan.root | throwError "compact proof hints failed"
 let t4 ← IO.monoMsNow
 logInfo m!"actual authentic native source gate accepted {{data.frames.length}} frames; envelope {{t1-t0}}ms; readback {{t2-t1}}ms; exact binding {{t3-t2}}ms; compact checker {{t4-t3}}ms"
-- The independently stock-checked PA derivation does not depend on that
-- runtime observation or on the native checker. It uses the exact plan.
theorem paProof : Derives .pa [] exactFormula := CompactPA.verify_derives exactCertificate
theorem verified : accept .pa exactFormula {tag}OriginalData.certificate = true := CompactPA.verify_sound exactCertificate
#print axioms exactTarget
#print axioms exactCertificate
#print axioms paProof
#print axioms verified
run_cmd do
 let env ← getEnv
 unless (env.find? nativeName).isNone do throwError "original native proof was imported"
 logInfo "original target declaration absent; distinct zero-axiom stock PA proof"
end {tag}Bound
"""
 (R/(tag+'Bound.lean')).write_text(source,encoding='utf8')
 rows.append(run(tag+'BoundCompile',['lean','-M','2048','-o',tag+'Bound.olean',tag+'Bound.lean']))
 (R/'SecondNativeBindingResults.json').write_text(json.dumps(rows,indent=2),encoding='utf8')
 continue
 proof=f"""import {tag}Bound
open Lean WholeSource
namespace {tag}KernelEnvelope
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
theorem exactShape : (FastNativeEnvelope.run {tag}TraceData.data.frames).isSome = true := by decide
#print axioms exactShape
end {tag}KernelEnvelope
"""
 (R/(tag+'KernelEnvelope.lean')).write_text(proof,encoding='utf8')
 rows.append(run(tag+'KernelEnvelope',['lean','-M','1536',tag+'KernelEnvelope.lean'],timeout=60,expect_success=False))
 # Try the entire exact raw/source/model gate under strict bounded kernel
 # evaluation separately from the zero-axiom PA proof.
 whole=f"""import {tag}Bound
open Lean
namespace {tag}KernelGate
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
theorem exactNativeGate : BoundPA.nativeGate {tag}TraceData.data {tag}Bound.nativeName {tag}Bound.exactFormula = true := by decide
#print axioms exactNativeGate
theorem exactAccepted : BoundPA.accepted {tag}TraceData.data {tag}Bound.nativeName {tag}Bound.exactFormula {tag}Plan.rows {tag}Plan.root = some {tag}OriginalData.certificate := by
  unfold BoundPA.accepted
  rw [exactNativeGate]
  exact {tag}Bound.exactCertificate
#print axioms exactAccepted
end {tag}KernelGate
"""
 (R/(tag+'KernelGate.lean')).write_text(whole,encoding='utf8')
 rows.append(run(tag+'KernelGate',['lean','-M','1536',tag+'KernelGate.lean'],timeout=60,expect_success=False))
 (R/'NativeBindingResults.json').write_text(json.dumps(rows,indent=2),encoding='utf8')
