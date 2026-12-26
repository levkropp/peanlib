import QuotSelectComplete
namespace RustQuot
open Lean4Lean RustRec RustApp RustCore RustEval RustIota RestrictedDependent
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

/-- Source-model quotient selection with an abstract, separately certified major normalizer. The function models the source's ordering: retrieve the major, normalize it, then recognize the constructor; no assertion about native WHNF is inferred. -/
def sourceQuotAfter (normalize : VExpr → Option VExpr) (k : QKind) (args : List VExpr) : Option VExpr :=
  if parseApp ExactQuot.reduceQuotRust QuotGrammar.reduceQuotRust then
    (reducePlan k).bind fun (majorIdx,argIdx) =>
    args[majorIdx]?.bind fun original =>
    (normalize original).bind fun major =>
    args[argIdx]?.bind fun f =>
    match (rawSpine major).1,(rawSpine major).2.reverse with
    | .const `Quot.mk _,[_,_,a] => some (apps f (a::args.drop (majorIdx+1)))
    | _,_=>none
  else none

theorem source_quot_after_sound (normalize : VExpr → Option VExpr) (k : QKind)
    (args : List VExpr) (out : VExpr) (h : sourceQuotAfter normalize k args=some out) :
    ∃ majorIdx argIdx original major f ls alpha rel a,
      reducePlan k=some (majorIdx,argIdx) ∧ args[majorIdx]?=some original ∧
      normalize original=some major ∧ args[argIdx]?=some f ∧
      major=apps (.const `Quot.mk ls) [alpha,rel,a] ∧
      out=apps f (a::args.drop (majorIdx+1)) := by
  simp only [sourceQuotAfter,source_quot_reduce,reduceIte,Option.bind_eq_some_iff] at h
  obtain ⟨⟨m,i⟩,hm,original,ho,maj,hn,f,hf,hr⟩ := h
  have he := raw_spine_exact maj
  cases hh : (rawSpine maj).1 <;> simp [hh] at hr
  case const n ls =>
    by_cases hc : n=`Quot.mk
    · subst n
      cases ha : (rawSpine maj).2.reverse with
      | nil => simp [ha] at hr
      | cons alpha tail =>
        cases tail with
        | nil => simp [ha] at hr
        | cons rel tail =>
          cases tail with
          | nil => simp [ha] at hr
          | cons a tail =>
            cases tail with
            | nil =>
              simp [ha] at hr
              rw [hh,ha] at he
              exact ⟨m,i,original,maj,f,ls,alpha,rel,a,hm,ho,hn,hf,he.symm,hr.symm⟩
            | cons a as => simp [ha] at hr
    · simp [hc] at hr

theorem source_quot_after_identity (k : QKind) (args : List VExpr) :
    sourceQuotAfter some k args = sourceQuotReduce k args := by
  simp [sourceQuotAfter,sourceQuotReduce,Option.bind_some] <;> rfl

/-- Completeness for the modeled source branch, conditional on an actual normalizer result. -/
theorem source_quot_after_complete (normalize : VExpr → Option VExpr) (k : QKind)
    (args : List VExpr) (m i : Nat) (original major f : VExpr) (ls : List VLevel)
    (alpha rel a : VExpr) (hp : reducePlan k=some (m,i))
    (ho : args[m]?=some original) (hn : normalize original=some major)
    (hf : args[i]?=some f) (hc : major=apps (.const `Quot.mk ls) [alpha,rel,a]) :
    sourceQuotAfter normalize k args=some (apps f (a::args.drop (m+1))) := by
  simp only [sourceQuotAfter,source_quot_reduce,reduceIte,hp,Option.bind_some,ho,hn,hf,hc,raw_spine_apps_complete,rawSpine]
  rfl

/-- Exact characterization of the abstract-normalizer source model. This does not assert that a supplied function implements native WHNF. -/
theorem source_quot_after_iff (normalize : VExpr → Option VExpr) (k : QKind)
    (args : List VExpr) (out : VExpr) :
    sourceQuotAfter normalize k args=some out ↔
    ∃ m i original major f ls alpha rel a,
      reducePlan k=some (m,i) ∧ args[m]?=some original ∧
      normalize original=some major ∧ args[i]?=some f ∧
      major=apps (.const `Quot.mk ls) [alpha,rel,a] ∧
      out=apps f (a::args.drop (m+1)) := by
  constructor
  · exact source_quot_after_sound normalize k args out
  · rintro ⟨m,i,original,major,f,ls,alpha,rel,a,hp,ho,hn,hf,hc,rfl⟩
    exact source_quot_after_complete normalize k args m i original major f ls alpha rel a hp ho hn hf hc

#print axioms source_quot_after_complete
#print axioms source_quot_after_iff
#print axioms source_quot_after_sound
#print axioms source_quot_after_identity
end RustQuot
