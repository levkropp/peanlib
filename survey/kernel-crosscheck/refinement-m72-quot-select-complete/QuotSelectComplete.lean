import QuotReduce
namespace RustQuot
open Lean4Lean RustRec RustApp RustCore RustEval RustIota RestrictedDependent
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

/-- Arbitrary application lists are read back by the exact source-model spine walker, not just a fixed three-argument fixture. -/
theorem raw_spine_apps_complete (f : VExpr) (as : List VExpr) :
    rawSpine (apps f as) = ((rawSpine f).1, as.reverse ++ (rawSpine f).2) := by
  induction as generalizing f with
  | nil => cases h : rawSpine f <;> simp [apps,h]
  | cons a as ih =>
    rw [show apps f (a::as) = apps (.app f a) as from rfl, ih]
    cases h : rawSpine f <;> simp [rawSpine,h,List.reverse_cons,List.append_assoc]

/-- The exact pre-reduced constructor selection succeeds whenever the authenticated source grammar and its argument preconditions hold. -/
theorem source_quot_plan_complete (k : QKind) (args : List VExpr) (majorIdx argIdx : Nat)
    (major f : VExpr) (ls : List VLevel) (alpha rel a : VExpr)
    (hp : reducePlan k = some (majorIdx,argIdx)) (hm : args[majorIdx]? = some major)
    (hf : args[argIdx]? = some f) (hc : major = apps (.const `Quot.mk ls) [alpha,rel,a]) :
    sourceQuotReduce k args = some (apps f (a::args.drop (majorIdx+1))) := by
  simp only [sourceQuotReduce,source_quot_reduce,reduceIte,hp,Option.bind_some,hm,hf,hc,raw_spine_apps_complete,rawSpine]
  rfl

/-- Exact iff characterization, including arbitrary trailing applications. -/
theorem source_quot_reduce_iff (k : QKind) (args : List VExpr) (out : VExpr) :
    sourceQuotReduce k args = some out ↔
    ∃ majorIdx argIdx major f ls alpha rel a,
      reducePlan k=some (majorIdx,argIdx) ∧ args[majorIdx]?=some major ∧
      args[argIdx]?=some f ∧ major=apps (.const `Quot.mk ls) [alpha,rel,a] ∧
      out=apps f (a::args.drop (majorIdx+1)) := by
  constructor
  · exact source_quot_plan_sound k args out
  · rintro ⟨m,i,maj,f,ls,alpha,rel,a,hp,hm,hf,hc,rfl⟩
    exact source_quot_plan_complete k args m i maj f ls alpha rel a hp hm hf hc

#print axioms raw_spine_apps_complete
#print axioms source_quot_plan_complete
#print axioms source_quot_reduce_iff
end RustQuot
