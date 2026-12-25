# Scalar natural factorization graph gateway

This is independently checked reusable graph infrastructure, **not** source-theorem coverage. The graph describes the scalar exponent `(Nat.factorization n) p`, not general Finsupp equality or arbitrary infinite functions. For input `n`, candidate factor `p`, result `e`, it is the conjunction:

* if the existing first-order PA natural primality predicate holds of `p`, the new PA valuation graph holds of `(p,n,e)`;
* if that predicate does not hold, `e=0`.

The two included independent PA+stock Lean replay receipts establish totality and functionality of this scalar graph using the already checked valuation projection totality and uniqueness, with both prime/nonprime branches explicit. The graph remains first-order PA, no additional primitive or trust assumption.

The stock `PrimeDecision.lean` reproduces the actual pinned Mathlib bounded primality test using the axiom-free stock `Nat.decidableBallLT` and independently proved bounded arithmetic equivalence; division decidability uses the checked PA comparison `dvdMod`. The stock scalar computation combines this decision with the clean valuation view. The combined standalone `GatewayFactor.lean` includes the valuation comparison gateway, the prime decision, and a two-way negative-export scalar factorization interpretation `nScalarFactorIff`. Every listed new proof/definition in `gateway-compare.log` audited with zero axioms.

For the actual source-facing view, `GatewayFactorExact.lean` uses the established constructive PrimeView and identical bounded primality decision. Its `scalarFactor` is kernel-definitional equal to the unmodified source scalar projection, and the equality between this source-facing computation and stock arithmetic computation is itself proved without axioms by the explicit decidable prime case split. The raw scalar factorization computation's actual dependency list is `[propext, Classical.choice, Quot.sound]`; the clean computation and both comparisons report `[]`. The raw definition is tested, not used to prove a source theorem. The fresh report `gateway-exact.log` records this distinction.

To reproduce: compile each `evidence/*/Replay.lean` independently using pinned stock Lean 4.33.1, clear Mathlib paths and compile `GatewayFactor.lean`, then append pinned Mathlib dependency paths and run `GatewayFactorExact.lean` fresh. No build objects are distributed. Source-facing exact theorem ports must still have their own actual PA proofs and fresh exact source-type audits. Generation sources are included under the original repository-relative staging layout; the combined stock module and standalone PA certificates suffice for independent verification.
