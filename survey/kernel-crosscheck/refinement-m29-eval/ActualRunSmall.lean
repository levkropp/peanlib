import ActualEvalSmall
import EvalRun
open Lean4Lean CompactDependent NativeEval RawReadback EvalMachine EvalBinding EvalRun ActualEval
def boundRun : Option (Nat × Nat × Nat × Nat) := do
  let ts←RawTermInvariant.run RawTermInvariant.empty rawTermRows
  let vs←RawReadback.decode rows #[]
  if !uniqueIds || !EvalBinding.checkAll ids ts events.toArray rawEvents then none else
    let o:Obs := ⟨fun i=>ts.terms[i]?,fun i=>levels[i]?,fun i=>(vs[i]?).map View.expr⟩
    let t←EvalRun.runBound o #[] events
    return (ts.terms.size,vs.size,levels.size,t.witnesses.length)
#eval boundRun
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem boundSmall : boundRun=some (7,7,1,16) := by decide +kernel
#print axioms boundSmall