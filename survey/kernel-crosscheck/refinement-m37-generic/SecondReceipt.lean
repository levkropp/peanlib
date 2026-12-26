import SharedEmitter
import ReceiptData
import SecondAuthority
open Lean Peanis
namespace SecondReceipt
theorem targetExact : ReceiptData.target=SecondAuthority.formula := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
run_cmd do
  let t0 ← IO.monoMsNow
  let .some ((ty,proof),n):=SharedDirect.run SecondAuthority.formula ReceiptData.certificate
    | throwError "shared producer rejected"
  unless ty==SecondAuthority.expectedType do throwError "wrong producer target"
  let t1 ← IO.monoMsNow
  Lean.Elab.Command.liftCoreM <| addDecl (.thmDecl {name:=`SecondReceipt.directProof,levelParams:=[],type:=ty,value:=proof})
  let t2 ← IO.monoMsNow
  logInfo m!"shared nodes {n}, emit {t1-t0}ms, stock addDecl {t2-t1}ms"
theorem exactTarget : SecondAuthority.statement := directProof
theorem exactReceiptTarget : Derives .pa [] ReceiptData.target := targetExact ▸ exactTarget
#print axioms targetExact
#print axioms directProof
#print axioms exactTarget
#print axioms exactReceiptTarget
end SecondReceipt