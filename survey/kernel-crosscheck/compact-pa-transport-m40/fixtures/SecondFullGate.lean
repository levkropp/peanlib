import SecondTaskR
import SecondPlanR
import SecondOriginalDataR
import CompactTransport
import TransportGate
open Lean Elab Command Peanis
namespace SecondFullGate
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

def nativeName : Name := "SecondReceipt.directProof".toName
def exactFormula : Form := SecondTask.formula
theorem exactTarget : exactFormula = SecondOriginalData.target := rfl
theorem exactCertificate : CompactPA.verified exactFormula SecondPlan.rows SecondPlan.root = some SecondOriginalData.certificate := rfl
run_cmd do
 let env ← getEnv
 unless (env.find? nativeName).isNone do throwError "original native proof present"
 let t0 ← IO.monoMsNow
 let bytes ← IO.FS.readFile "Candidate.compact.json"
 let .ok _ := TransportGate.acceptPacket "37afe31271470843cd1dbfaf34b373659df4ab8fd5d59d7537ab75a05aa0df4a" "0a0fd18ef6acb2af037fe6d486575e1150bf22d58ca41772fb69a0ccb570f076" bytes nativeName exactFormula SecondPlan.rows SecondPlan.root | throwError "actual transport gate refused"
 let t1 ← IO.monoMsNow
 logInfo m!"actual transport acceptance API completed in {t1-t0}ms; exact independent PA proof follows"
theorem paProof : Derives .pa [] exactFormula := CompactPA.verify_derives exactCertificate
theorem verified : accept .pa exactFormula SecondOriginalData.certificate = true := CompactPA.verify_sound exactCertificate
#print axioms exactTarget
#print axioms exactCertificate
#print axioms paProof
#print axioms verified
run_cmd do
 let env ← getEnv
 unless (env.find? nativeName).isNone do throwError "original native proof imported"
 logInfo "original native proof absent; distinct stock checked PA proof"
end SecondFullGate
