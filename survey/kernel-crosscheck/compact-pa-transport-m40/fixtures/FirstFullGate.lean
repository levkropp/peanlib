import FirstTaskR
import FirstPlanR
import FirstOriginalDataR
import CompactTransport
import TransportGate
open Lean Elab Command Peanis
namespace FirstFullGate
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
 let .ok _ := TransportGate.acceptPacket "f16f04dd820dce83c3c5e7d223bd5119b8b94a648245aa4799a9fbed67e30a12" "ff944f849fe1b6737cf89d78e301997449660ce78a2c9ea5cafc9ebef7b9d01d" bytes nativeName exactFormula FirstPlan.rows FirstPlan.root | throwError "actual transport gate refused"
 let t1 ← IO.monoMsNow
 logInfo m!"actual transport acceptance API completed in {t1-t0}ms; exact independent PA proof follows"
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
end FirstFullGate
