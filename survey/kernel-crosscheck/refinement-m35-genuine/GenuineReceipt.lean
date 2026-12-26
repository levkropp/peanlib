import SharedEmitter
import ReceiptData
open Lean Peanis
namespace GenuineReceipt

/-- Independently transcribed task-only normalized PA formula, not derived
from the receipt proof or producer output. Exact source task SHA is pinned
in ReceiptBinding.json. -/
def authorizedFormula : Form :=
  .allN (.allN (.imp (.imp (.eq (.mul (.var 1) (.var 0)) .zero) .bot)
    (.imp (.eq (.var 0) .zero) .bot)))
theorem targetExact : ReceiptData.target=authorizedFormula := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
run_cmd do
  let t0 ← IO.monoMsNow
  let .some ((ty,proof),n):=SharedDirect.run authorizedFormula ReceiptData.certificate
    | throwError "shared producer rejected exact receipt"
  let t1 ← IO.monoMsNow
  Lean.Elab.Command.liftCoreM <| addDecl (.thmDecl {name:=`GenuineReceipt.directProof,levelParams:=[],type:=ty,value:=proof})
  let t2 ← IO.monoMsNow
  logInfo m!"shared nodes {n}, emit {t1-t0}ms, stock addDecl {t2-t1}ms"

theorem exactTarget : Derives .pa [] authorizedFormula := directProof
theorem exactReceiptTarget : Derives .pa [] ReceiptData.target := targetExact ▸ exactTarget
#print axioms targetExact
#print axioms directProof
#print axioms exactTarget
#print axioms exactReceiptTarget
end GenuineReceipt