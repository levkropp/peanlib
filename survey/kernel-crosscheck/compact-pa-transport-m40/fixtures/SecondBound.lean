import SecondTaskR
import SecondPlanR
import SecondOriginalDataR
import SecondTraceData
import BoundPA
open Lean Elab Command Peanis
namespace SecondBound
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

def nativeName : Name := "SecondReceipt.directProof".toName
def exactFormula : Form := SecondTask.formula
theorem exactTarget : exactFormula = SecondOriginalData.target := rfl
theorem exactCertificate : CompactPA.verified exactFormula SecondPlan.rows SecondPlan.root = some SecondOriginalData.certificate := rfl

-- This ordinary metaprogram observes the actual restricted native gate on
-- authentic bound data. No theorem is constructed from its Boolean result.
run_cmd do
 let env ← getEnv
 unless (env.find? nativeName).isNone do throwError "original native proof present"
 let data := SecondTraceData.data
 let t0 ← IO.monoMsNow
 let some xs := FastNativeEnvelope.run data.frames | throwError "native envelope failed"
 let t1 ← IO.monoMsNow
 let some b := ClosedTraceVerifierProved.readback data | throwError "source readback failed"
 let t2 ← IO.monoMsNow
 unless FastNativeEnvelope.rootOK xs data.frames data.target do throwError "exact roots failed"
 unless data.frames.all (BoundPA.scopeOK data b) do throwError "scope failed"
 unless BoundPA.binding b data.target nativeName (BoundPA.header exactFormula) do throwError "exact source/runtime binding failed"
 let t3 ← IO.monoMsNow
 let some _ := CompactPA.verified exactFormula SecondPlan.rows SecondPlan.root | throwError "compact proof hints failed"
 let t4 ← IO.monoMsNow
 logInfo m!"actual authentic native source gate accepted {data.frames.length} frames; envelope {t1-t0}ms; readback {t2-t1}ms; exact binding {t3-t2}ms; compact checker {t4-t3}ms"
-- The independently stock-checked PA derivation does not depend on that
-- runtime observation or on the native checker. It uses the exact plan.
theorem paProof : Derives .pa [] exactFormula := CompactPA.verify_derives exactCertificate
theorem verified : accept .pa exactFormula SecondOriginalData.certificate = true := CompactPA.verify_sound exactCertificate
#print axioms exactTarget
#print axioms exactCertificate
#print axioms paProof
#print axioms verified
run_cmd do
 let env ← getEnv
 unless (env.find? nativeName).isNone do throwError "original native proof was imported"
 logInfo "original target declaration absent; distinct zero-axiom stock PA proof"
end SecondBound
