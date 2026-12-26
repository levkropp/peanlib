# Complete prime-power divisor ranges, arbitrary generic folds

Three catalogued exact Mathlib theorems:

- Nat.prod_properDivisors_prime_pow
- Nat.prod_divisors_prime_pow
- Nat.sum_properDivisors_prime_nsmul

A fourth actual theorem, Nat.sum_divisors_prime_pow, is independently verified with the identical full raw source gate, but the current v2 source catalog omits the explicitly named to_additive declaration at the pinned Mathlib source line 516.  It is retained in unindexed-actual-source.json with the source module, blob, line and attribute and **receives zero ledger credit** until an independent catalog admission.

The unconditional first-order PA derivation proves every prime-power divisor is exactly a power p^j with j≤k, and the converse, along with power positivity, monotone and strictly monotone exponent order, the prime lower bound and beta-append.  The native realization retains the complete original universe, arbitrary monoid/additive monoid and arbitrary f:Nat→α.  Every actual clean proper/full divisor list is exactly the strictly increasing mapped range p^0,…,p^(k−1) or p^0,…,p^k, including k=0.  The proof uses explicit decidable bounded exponent witnesses and complete finite membership/order equivalence, not arbitrary selection.  Generic folds follow by list map composition.  We are not arithmetizing arbitrary monoid values, nor specializing the original generic theorem; the finite index arithmetic carries the supplied fold structure faithfully.

Each actual stock Lean 4.33.1 fresh gate compares the full original type at the raw universe parameters, validates a raw typed let, requires PA export reachability, checks proof axiom list [], and excludes its original Mathlib theorem transitively including opaque values.  Raw types have [propext,Quot.sound,Classical.choice].  Official stock PA certificate, linked proof and standalone Replay are preserved; no slean is used.
