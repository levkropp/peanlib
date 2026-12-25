# Actual rational addition and subtraction

Ten independently verified PA certificates derive signed-balance divisibility and the gcd of the optimized common-denominator numerator. The proof handles arbitrary signed numerator codes (including zero and negative signs), uses the actual gcd-quotient complementary denominators, proves both are coprime to the signed sum magnitude by divisor cancellation, and establishes the original reduced-denominator gcd identity and its full denominator scaling. The proof is retained in generate.mjs and the pinned/replayed receipt chain.

RatAdditionBridge.lean gives the actual pinned Rat.add and Rat.sub computational operations, including the gcd=1 shortcut and the reduced common-denominator branch. The PA addition certificate supplies the otherwise classical gcd identity and reducedness proof fields. Actual signed subtraction is obtained through a separately normalized computational field formula; its relationship to addition of a negated numerator is constructively proved. Equality to full common denominator normalization, denominator divisibility, and integer addition/subtraction denominator invariance use existing choice-free signed, gcd-reduction, integer difference and product bridges. NNRat addition is separately normalized to the identical source subtype and arithmetic data fields.

All 20 exact source theorem aliases directly instantiate the PA addition export, and each original Mathlib type is compared, kernel-assigned and independently freshly imported with empty normalized proof-axiom dependencies. Raw source type dependencies are explicitly recorded separately, and RawSourceAudit.lean/.log are the independent portable pinned-source release gate.

Reproduce using pinned Peanis, Lean and Mathlib workspaces:

    node survey/rat-addition/generate.mjs
    python survey/rat-addition/exact.py

Depends on rat-product, rat-signed-normalize, rat-normalize, rat-order, rat-core, GraphHost and pinned Peanis.Analysis.Integers.