# Divergence of the sum of reciprocals of primes — complete PA derivation and exact semantic comparison

Target: Mathlib's `not_summable_one_div_on_primes` from `Mathlib.NumberTheory.SumPrimeReciprocals`, exact pinned revision 0df444a360eaa60ab8c11dca51a86af692955474.

This record is **semantic equivalence only**, not exact source credit. The literal original statement includes real-valued infinite summability; no original source proof is reused. The actual independent object-language PA certificate proves a closed first-order arithmetized divergence theorem:

    for all m, there exist L,a,b,c,d,D,W, WeightGraph(0,L,a,b,c,d,D,W) and 0<D and m*D<=W.

WeightGraph is the exact canonical finite rational accumulation formula of the previously released arithmetic proof: recurrences over beta-coded natural numerator and denominator scan all p<L, selecting primes, with D'=pD and W'=D+pW. Complete arithmetic totality of every representation and all iterative block accumulation are derived within PA, not supplied by the host. The standalone proof uses the actual historical pinned stock Peanis v0.0.1 eeb77c79c5cb80abfa709301af9cc02f0c346081 and official Lean 4.33.1, with six zero-axiom declarations. The optional newer verifier failed because of a resource cap; no success or provenance is attributed to that failed route.

The host comparison is written independently of the closed coded theorem in `host/DivergenceEquivalence.lean`. It turns the assumed raw nonsummability statement into unbounded finite sums using the general nonnegative-series theorem, identifies those sums exactly with the rational traces, and constructs beta-code witnesses using the separately checked canonical beta_append theorem. Conversely, assuming arbitrary coded unbounded data, it derives nonsummability via the ordinary finite-sum bound for any hypothetical summability witness. Both directions and the iff are separately checked. The raw type, iff, and directional typed assignments are fresh kernel checks. The only host axioms are [propext, Classical.choice, Quot.sound], disclosed separately from the closed PA derivation's empty axiom list. `host/DivergenceSemantic.lean` exports the actual raw proposition from the independent PA theorem via codedToRaw.

The root Replay.lean is the original unchanged standalone accepted PA proof. The host Replay.lean is the separately certified canonical beta_append proof. Their entire prelude is byte-identical; host/DivergenceReplay.lean imports the canonical beta kernel and contains the exact final proof body with namespace Replay renamed to DivergenceReplay. A fresh source audit confirms the closed PA export and verified certificate reachable from the final source theorem, excludes original target, aliases and half/rough proof dependencies even through opaque bodies/types, and confirms equivalence directions do not depend on the closed PA result. No novel mathematical result or direct exact Mathlib port is claimed.

`check-stock.ps1` reproduces the independent stock source checks with the pinned Mathlib dependency tree available in LEAN_PATH. The arithmetic receipt remains independently replayable with stock Lean alone.

