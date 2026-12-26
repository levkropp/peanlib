namespace Peanlib.PartrecEval
open Peanlib.PartrecDecode Nat.Partrec.Code

theorem traceIff (c:Combined) {k:Nat} {a:Code} {n x:Nat} :
    TraceG k (encodeCode a) n x ↔ evalCF k a n=some x := by
  constructor
  · intro h
    have e:=traceRead (decoderCert c) h
    rw [decodeEncodePA] at e
    exact e
  · exact evalTrace c

theorem monoPA (c:Combined) {k h:Nat} {a:Code} {n x:Nat} (leq:k≤h) (p:evalCF k a n=some x) :
    evalCF h a n=some x :=
  (traceIff c).mp (traceMono c leq ((traceIff c).mpr p))
end Peanlib.PartrecEval
