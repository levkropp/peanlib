# Actual Rat and NNRat multiplication from PA cross-gcd cancellation

The verified product certificate proves the independently derived coprime cross-cancellation grid and original-product gcd identity directly in PA:

- Inputs are two gcd-reduced fractions with arbitrary signed numerators (the natural graph uses their magnitudes) and positive denominators.
- Cross factors are the two actual numerator/other-denominator gcds, with exact quotient scaling witnesses.
- The product of the four reduced quotient factors is coprime in the numerator/denominator coordinates.
- The product of the two cross factors equals the gcd of the original numerator-magnitude and denominator products.

RatProductBridge.lean's rmul matches the full actual Lean Rat.mul computational fields; the PA theorem supplies its reducedness proof field. Integer sign, exact quotient, multiplication, association, common factor restoration, and positive cancellation are derived with empty axiom dependencies. The new normalized nnmul is definitionally identical to the original NNRat multiplication on the full subtype. Product equality to canonical gcd normalization and numerator/denominator scaling are independently proved, without importing the original Mathlib theorem proofs. Each exact theorem directly instantiates its own actual checked PA export as the product certificate parameter.

All 13 exact Mathlib aliases passed fresh kernel original-type assignment checks and zero proof-axiom audits. Four PA certificates are independently verified (three are dependencies in the direct product certificate). RawSourceAudit.lean/.log preserve the independent pinned source-type dependency audit; both metadata positions explicitly record the actual raw source-type dependencies, distinct from the axiom-free normalized proofs.

Reproduce with pinned Peanis, Lean and Mathlib workspaces:

    node survey/rat-product/generate.mjs
    python survey/rat-product/exact.py

Depends on rat-signed-normalize, rat-normalize, rat-order, rat-core, GraphHost and pinned Peanis.Analysis.Integers.