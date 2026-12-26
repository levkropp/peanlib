import AppSource
import ExactEval
import EvalGrammar
namespace RustEval
open RustApp
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
theorem source_read : parseApp ExactEval.readRust EvalGrammar.readRust=true := by rfl
theorem source_eval : parseApp ExactEval.evalRust EvalGrammar.evalRust=true := by rfl
theorem source_push : parseApp ExactEval.pushRust EvalGrammar.pushRust=true := by rfl
theorem source_frame : parseApp ExactEval.frameRust EvalGrammar.frameRust=true := by rfl
theorem source_closure : parseApp ExactEval.closureRust EvalGrammar.closureRust=true := by rfl
theorem source_env_get : parseApp ExactEval.getRust EvalGrammar.getRust=true := by rfl
theorem source_eval_miss : parseApp ExactEval.missRust EvalGrammar.missRust=true := by rfl
theorem source_eval_wide : parseApp ExactEval.wideRust EvalGrammar.wideRust=true := by rfl
#print axioms source_eval_miss
#print axioms source_eval_wide
#print axioms source_read
#print axioms source_eval
#print axioms source_push
#print axioms source_frame
#print axioms source_closure
#print axioms source_env_get
end RustEval
