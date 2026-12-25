# Signed rational canonical normalization

The normalized full-domain normSigned and divSigned are definitionally equal to pinned Lean/Mathlib mkRat and Rat.divInt. Signed division handles every Int numerator and every Int denominator, including denominator zero and negative denominators. The implementation uses gcd quotient coprimality and genuine exact division of signed integers; the negative numerator quotient magnitude is proved from arithmetic remainder uniqueness. The signed scaling relation, divisor witnesses and sign preservation use primitive Int constructor cases and existing PA-supported Nat graph witnesses, avoiding imported classical algebra proofs.

Six direct PA certificates verify sign-preserving scaling, canonical zero, scaled divisor witnesses, and reduced gcd-one normalization. The 18 exact source theorem aliases cover original rational sign and denominator comparisons, arbitrary signed quotient zero/nonzero, signed numerator/denominator divisibility, integer embedding and the actual rational negation formula. Each proof is independently checked and freshly imported, with the raw source type's axiom dependencies listed separately from the empty-axiom normalized proof. RawSourceAudit.lean/.log record the separate portable original Mathlib type audit.

Reproduce with pinned Peanis, Lean and Mathlib:

    node survey/rat-signed-normalize/generate.mjs
    python survey/rat-signed-normalize/exact.py

Dependencies: rat-core, rat-order, rat-normalize, GraphHost and the pinned Peanis.Analysis.Integers module.