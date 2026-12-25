# Natural valuation and stripped-quotient graph gateway

**This is proof infrastructure, not exact Mathlib source-theorem coverage.** Seven independently checked PA certificates establish totality of the joint exponent/quotient graph, totality and functionality of each scalar projection, and joint exponent and quotient functionality. Every certificate includes its actual task, linked proof, standalone stock Lean replay, and hash-bound receipt. The certificates were separately checked by the Peanis kernel and replayed in stock Lean. No compiled objects are included.

For natural base `p`, input `n`, exponent `e` and stripped quotient `q`, define the graph by the conjunction:
- `p ≤ 1 → e = 0`;
- `n = 0 → e = 0` (independent exception);
- there exists `u` satisfying the existing PA power graph `power(p,e,u)` and `u*q=n`;
- `1 < p → n ≠ 0 → ¬ p ∣ q`.

`valuation(p,n,e)` existentially projects out `q`; `strip(n,p,q)` existentially projects out `e`. These are first-order PA abbreviations only, no new trusted primitives. The totality proof applies strong induction on `n`: exceptional bases/zero and nondivisibility give `(0,n)`; otherwise take a proper factor by `p`, invoke induction, and increase the exponent. Functionality uses the maximal power divisibility characterization and cancellation with positivity. The edge cases are part of the graph, not silently omitted premises.

The clean stock-Lean `Peanlib.ValuationView.maxPowDvdDiv` mirrors the pinned Mathlib computational recursion, but its decreasing proof uses only independently established Nat quotient arithmetic. The compiler-generated generic equation theorem for well-founded recursion involves quotient/function extensionality; the clean proof avoids it entirely by pointwise induction over the actual fuel recursor. The resulting specification, both graph uniqueness and the two-way negative-export interpretations `nValIff` and `nStripIff` are checked with **no axioms**. `GatewayCompare.lean` is an independent combined stock-only module; `gateway-compare.log` preserves all actual zero-axiom audits.

`GatewayExactProbe.lean` imports only this clean comparison plus pinned Mathlib, checks actual kernel-definitional equality of each raw computation to the clean one, and records the complete raw dependency list and empty clean dependencies for `padicValNat`, `Nat.divMaxPow`, and `Nat.maxPowDvdDiv`. The raw types carry `[propext, Classical.choice, Quot.sound]`; these dependencies are not filtered. The clean proof does not depend on their raw spelling, and later exact source ports must themselves pass the fresh original raw source type gate. This probe alone is not a source theorem port.

Reproduction: use pinned Lean 4.33.1 and compile individual `evidence/*/Replay.lean` files with no Mathlib path. Compile `GatewayCompare.lean` stock-only to `GatewayCompare.olean`, then set `LEAN_PATH` to this directory followed by pinned Mathlib dependency paths and run `GatewayExactProbe.lean` in a fresh Lean process. The source fragments `CleanView.lean`, `Spec.lean`, and `ValueComparison.lean` and the checked PA expression/proof source `valuation-helpers.mjs` are provided for reuse. The generator scripts expect the fragments under `.work/nat-valuation10` from the repository root; the combined stock module is sufficient for independent verification without private staging files.
