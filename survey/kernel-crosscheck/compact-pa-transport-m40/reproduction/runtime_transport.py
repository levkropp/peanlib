from pathlib import Path
import os,subprocess,time,json,hashlib
R=Path(__file__).resolve().parent;T=R.parent
paths=['slean-direct-refinement-m37-generic','slean-direct-refinement-m30-closure','slean-direct-refinement-m15-iota','slean-peanis-m7-build','lean4lean-m7/.lake/build/lib/lean','lean4lean-m7/.lake/packages/batteries/.lake/build/lib/lean','peanis-stock-replay-core-m11']
env={**os.environ,'LEAN_PATH':os.pathsep.join(str(T/x) for x in paths)+os.pathsep+str(R),'LEAN_SRC_PATH':''}
def run(label,args):
 t=time.perf_counter();p=subprocess.run(args,cwd=R,env=env,capture_output=True,timeout=150)
 (R/(label+'.log')).write_bytes(p.stdout+p.stderr)
 row={'label':label,'wall_s':time.perf_counter()-t,'status':p.returncode}
 print(json.dumps(row),p.stdout[-450:].decode(errors='replace').encode('ascii','backslashreplace').decode(),flush=True)
 assert p.returncode==0,(label,p.stdout[-1200:],p.stderr[-300:])
 return row
rows=[]
for tag,target in [('First','GenuineReceipt.directProof'),('Second','SecondReceipt.directProof')]:
 m=json.loads((R/(tag+'Transport.json')).read_text(encoding='utf8')); w=m['wireSha256']; h=m['traceSha256']
 # Imported exact M37 data is used only to independently check the codec,
 # not by the later compact runtime gate (avoids proof-data source compile).
 codec=f"""import CompactTransport
import {tag}TraceData
open Lean Elab Command WholeSource
run_cmd do
 let bytes ← IO.FS.readFile "{tag}Transport.compact.json"
 let .ok parsed := Json.parse bytes | throwError "invalid transport JSON"
 let .ok data := CompactTransport.decodePinned "{w}" "{h}" bytes | throwError "compact typed decode rejected"
 let expected := CompactTransport.jdata "{w}" "{h}" {tag}TraceData.data
 let actual := CompactTransport.jdata "{w}" "{h}" data
 unless expected.compress==actual.compress && parsed.compress==actual.compress do throwError "transport changed typed normalized data"
 logInfo m!"exact canonical roundtrip for every imported source/runtime/environment/frame/target/context row; frames={{data.frames.length}}"
 let wrong := CompactTransport.decodePinned "wrong" "{h}" bytes
 unless wrong.isOk == false do throwError "wrong wire identity accepted"
 let .ok arr := parsed.getArr? | throwError "outer transport"
 let bad := Json.arr (arr.setIfInBounds 0 (.str "foreign-schema"))
 unless (CompactTransport.decode bad).isOk == false do throwError "foreign schema accepted"
 let .ok fs := arr[7]!.getArr? | throwError "frames"
 let .ok first := fs[0]!.getArr? | throwError "first frame"
 let badMode := Json.arr (arr.setIfInBounds 7 (.arr (fs.setIfInBounds 0 (.arr (first.setIfInBounds 2 (.str "Invalid"))))))
 unless (CompactTransport.decode badMode).isOk == false do throwError "wrong frame mode accepted"
 logInfo "wrong wire, foreign schema, and malformed mode rejected"
"""
 (R/(tag+'CodecWitness.lean')).write_text(codec,encoding='utf8')
 rows.append(run(tag+'CodecWitness',['lean','-M','2048',tag+'CodecWitness.lean']))
 source=f"""import {tag}TaskR
import {tag}PlanR
import {tag}OriginalDataR
import CompactTransport
import TrieBoundPA
open Lean Elab Command Peanis
namespace {tag}Runtime
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

def nativeName : Name := "{target}".toName
def exactFormula : Form := {tag}Task.formula
theorem exactTarget : exactFormula = {tag}OriginalData.target := rfl
theorem exactCertificate : CompactPA.verified exactFormula {tag}Plan.rows {tag}Plan.root = some {tag}OriginalData.certificate := rfl
run_cmd do
 let env ← getEnv
 unless (env.find? nativeName).isNone do throwError "original native proof present"
 let t0 ← IO.monoMsNow
 let bytes ← IO.FS.readFile "Candidate.compact.json"
 let .ok data := CompactTransport.decodePinned "{w}" "{h}" bytes | throwError "compact typed trace decoder rejected"
 let n := data.frames.length
 unless n>0 do throwError "empty trace"
 let t1 ← IO.monoMsNow
 let some xs := FrameTrie.run data.frames | throwError "native envelope failed"
 let t2 ← IO.monoMsNow
 let some b := ClosedTraceVerifierProved.readback data | throwError "source readback failed"
 let t3 ← IO.monoMsNow
 unless TrieBoundPA.rootOK xs data.frames data.target do throwError "exact roots failed"
 unless data.frames.all (BoundPA.scopeOK data b) do throwError "scope failed"
 unless BoundPA.binding b data.target nativeName (BoundPA.header exactFormula) do throwError "exact source/runtime binding failed"
 let t4 ← IO.monoMsNow
 let some _ := CompactPA.verified exactFormula {tag}Plan.rows {tag}Plan.root | throwError "compact proof hints failed"
 let t5 ← IO.monoMsNow
 logInfo m!"runtime compact native accepted {{n}} frames; decode {{t1-t0}}ms; envelope {{t2-t1}}ms; readback {{t3-t2}}ms; binding {{t4-t3}}ms; compact checker {{t5-t4}}ms"
theorem paProof : Derives .pa [] exactFormula := CompactPA.verify_derives exactCertificate
theorem verified : accept .pa exactFormula {tag}OriginalData.certificate = true := CompactPA.verify_sound exactCertificate
#print axioms exactTarget
#print axioms exactCertificate
#print axioms paProof
#print axioms verified
run_cmd do
 let env ← getEnv
 unless (env.find? nativeName).isNone do throwError "original native proof imported"
 logInfo "original native proof absent; distinct stock checked PA proof"
end {tag}Runtime
"""
 (R/(tag+'Runtime.lean')).write_text(source,encoding='utf8')
 (R/'Candidate.compact.json').write_bytes((R/(tag+'Transport.compact.json')).read_bytes())
 rows.append(run(tag+'RuntimeCompile',['lean','-M','2048','-o',tag+'Runtime.olean',tag+'Runtime.lean']))
 (R/'RuntimeTransportResults.json').write_text(json.dumps(rows,indent=2),encoding='utf8')
