import EvalSource
import ExactEvalMemo
import EvalMemoGrammar
namespace RustEval
open RustApp
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
theorem source_open_slot : parseApp ExactEvalMemo.openSlotRust EvalMemoGrammar.openSlotRust=true := by rfl
theorem source_eval_node : parseApp ExactEvalMemo.nodeRust EvalMemoGrammar.nodeRust=true := by rfl
theorem source_eval_slow : parseApp ExactEvalMemo.slowRust EvalMemoGrammar.slowRust=true := by rfl
theorem source_open_const : parseApp ExactEvalMemo.openConstRust EvalMemoGrammar.openConstRust=true := by rfl
theorem source_closed_const : parseApp ExactEvalMemo.closedConstRust EvalMemoGrammar.closedConstRust=true := by rfl
#print axioms source_open_slot
#print axioms source_eval_node
#print axioms source_eval_slow
#print axioms source_open_const
#print axioms source_closed_const
end RustEval
