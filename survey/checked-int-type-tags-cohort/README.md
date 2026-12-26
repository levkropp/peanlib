# Signed integer multiplicative type-tag power identities in PA

Three exact original Mathlib theorems: Int.toAdd_pow, Int.toAdd_zpow, Int.ofAdd_mul.

The complete native Multiplicative Int power conversions reduce to ordinary signed integer multiplication with the factors in opposite order. For integer difference coordinates a-b and c-d, the PA proof certifies the exact equality between the balanced natural-coordinate encodings of the products in the two orders:
(a*c+b*d)+(d*a+c*b)=(b*c+a*d)+(c*a+d*b).
The existing published zero-axiom signed difference interpretation converts that actual first-order PA formula into the signed scalar multiplication equality. The theorem is used nontrivially in all three full original types, including arbitrary signed integer exponents in the latter two. No native original source theorem or mere definitional rfl is used.

The original source type reports Quot.sound and propext; the saved normalized theorem of each is zero-axiom. The independent stock Lean fresh checks bind each actual original declaration to the saved proof by the kernel and check the unmodified raw typed-let assignment, opaque transitive source theorem exclusion and actual PA export and verification dependencies.

To reproduce the canonical receipt, stage generator/comm.mjs in .work/int-type-tags161 in a Peanlib checkout. Use the actual checker pin recorded in the canonical evidence. For the native proof, compile the canonical deterministic namespace-isolated IntTagReplay.lean and the public rat-padic-norm-product-exact/NNRatIntegerSupport.lean, then IntTagExact.lean under stock Lean 4.33.1 with the pinned Mathlib workspace. Run each Fresh_*.lean in a separate stock invocation. The ledger records the relevant source hashes and actual stock logs.
