# isPrimePow_iff_factorization_eq_single — full PA semantic equivalence

The full existential PA prime-power criterion and positive singleton graph are equivalent, including all n and the exclusion of zero. Forward uses the uniform prime-power singleton theorem; backward deduces p prime from a positive exponent and actual prime-valued equality with the power graph. The entire original IsPrimePow proposition and Finsupp equality are checked in both directions.

The entire original Mathlib equality of finitely supported functions is interpreted as its full pointwise prime-value graph (not a specialization to one prime). The PA graph F(n,p,e) includes all n and all p: the prime valuation graph when p is prime and zero otherwise. The actual equality is recovered in the reverse native direction by Finsupp extensionality, not counted as exact. The canonical PA proof also verifies the complete power graph totality, used by the two bridge directions for factorization value computation.

All official stock Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 comparisons passed; the original raw type and host equivalence disclose propext, Classical.choice and Quot.sound separately. Actual original source theorem is excluded opaque-transitively. Coded PA proof uses no axioms.

To reproduce, copy single.mjs into an isolated .work/factorization-full165 folder in Peanlib, and run with pinned Peanis checked producer 0635186e36a48abecdb8b6631ecef31db10b353a, independently compile canonical Replay.lean with stock Lean in its own module folder. Compile the published prior GraphBridge.lean and RatValReplay.lean from survey/rat-padic-norm-basic-exact/prior, then SingleHost.lean and both fresh audit files with pinned Mathlib.
