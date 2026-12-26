namespace Peanlib.PartrecEval
open Peanlib.ScopeListSum Peanlib.ListEncodeGraph Nat.Partrec.Code
abbrev Combined := type_of% Replay.exportedNegative

theorem decoderCert (c:Combined) : Peanlib.PartrecDecode.Cert := fun no=>c (fun d _=>d no)
theorem appendCert (c:Combined) : AppendLaw := by
  intro a b n y no
  apply c
  intro _ rest
  apply rest
  intro app _
  exact app a b n y no
theorem pairInv (c:Combined) : UnpairPair := leUnpairPairPA (Peanlib.PartrecDecode.pairReceipt (decoderCert c))
theorem unpairInv (c:Combined) : PairUnpair := lePairUnpairPA (Peanlib.PartrecDecode.pairReceipt (decoderCert c))

theorem evalTrace (c:Combined) {k:Nat} {a:Code} {n x:Nat} (h:evalCF k a n=some x) : TraceG k (encodeCode a) n x :=
  traceOfExec (appendCert c) (execComplete (pairInv c) (unpairInv c) ⟨k,a⟩ n x h)

theorem boundPA (c:Combined) {k:Nat} {a:Code} {n x:Nat} (h:evalCF k a n=some x) : n<k := by
  apply Decidable.byContradiction
  intro deny
  apply c
  intro _ rest
  apply rest
  intro _ rest
  apply rest
  intro law _
  exact deny ((nLtIff _ _).mp (law k (encodeCode a) n x (evalTrace c h)))

theorem traceMono (c:Combined) {k h a n x:Nat} (leq:k≤h) (trace:TraceG k a n x) : TraceG h a n x := by
  intro deny
  apply c
  intro _ rest
  apply rest
  intro _ rest
  apply rest
  intro _ law
  exact law k h a n x ((nLeIff _ _).mpr leq) trace deny
end Peanlib.PartrecEval
