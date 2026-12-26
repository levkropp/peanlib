import FirstTaskR
import FirstPlanR
import FirstOriginalDataR
import CompactTransport
import TrieBoundPA
open Lean Elab Command Peanis
namespace FirstRuntime
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

def nativeName : Name := "GenuineReceipt.directProof".toName
def exactFormula : Form := FirstTask.formula
theorem exactTarget : exactFormula = FirstOriginalData.target := rfl
theorem exactCertificate : CompactPA.verified exactFormula FirstPlan.rows FirstPlan.root = some FirstOriginalData.certificate := rfl
run_cmd do
 let env ← getEnv
 unless (env.find? nativeName).isNone do throwError "original native proof present"
 let t0 ← IO.monoMsNow
 let bytes ← IO.FS.readFile "Candidate.compact.json"
 let .ok data := CompactTransport.decodePinned "f16f04dd820dce83c3c5e7d223bd5119b8b94a648245aa4799a9fbed67e30a12" "ff944f849fe1b6737cf89d78e301997449660ce78a2c9ea5cafc9ebef7b9d01d" bytes | throwError "compact typed trace decoder rejected"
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
 let some _ := CompactPA.verified exactFormula FirstPlan.rows FirstPlan.root | throwError "compact proof hints failed"
 let t5 ← IO.monoMsNow
 logInfo m!"runtime compact native accepted {n} frames; decode {t1-t0}ms; envelope {t2-t1}ms; readback {t3-t2}ms; binding {t4-t3}ms; compact checker {t5-t4}ms"
theorem paProof : Derives .pa [] exactFormula := CompactPA.verify_derives exactCertificate
theorem verified : accept .pa exactFormula FirstOriginalData.certificate = true := CompactPA.verify_sound exactCertificate
#print axioms exactTarget
#print axioms exactCertificate
#print axioms paProof
#print axioms verified
run_cmd do
 let env ← getEnv
 unless (env.find? nativeName).isNone do throwError "original native proof imported"
 logInfo "original native proof absent; distinct stock checked PA proof"
end FirstRuntime
