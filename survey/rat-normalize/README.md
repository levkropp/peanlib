# Choice-free gcd-reduced nonnegative rational quotient arithmetic

RatNormalizeBridge.lean independently reproduces the complete NNRat.divNat constructor, including its denominator-zero semantics. The positive-denominator branch computes the actual natural gcd, quotients, and their reduced invariant. Gcd quotient coprimality is derived using the gcd greatest-divisor property and constructive divisibility cancellation, not the imported normalization proof. The implementation is definitionally equal to the source constructor, with empty proof axiom dependencies.

The PA certificates establish positive-factor multiplication cancellation, invariance of cross-products under exact common-factor scaling, uniqueness of reduced coordinates, and an exact cross-multiplication equality criterion for normalized fractions. The denominator-zero branch is also verified. The six source aliases check the entire Mathlib types, including arbitrary natural input numerators and denominator zero where the source permits it; guarded sources preserve precisely the original nonzero premises. Source type dependencies are independently recorded, normalized proof dependencies are empty, and fresh kernel typed-let assignments confirm original types. RawSourceAudit.lean/.log are the separate pinned Mathlib declaration type scan.

Reproduce using the pinned checker and Mathlib environment:

    node survey/rat-normalize/generate.mjs
    python survey/rat-normalize/exact.py

Uses the preceding audited rat-core and rat-order bridges, GraphHost, and pinned Peanis.Analysis.Integers. Five PA certificates are verified, two directly used by the six exact aliases; the other three are used in the dependency closure of the canonical equality proof.