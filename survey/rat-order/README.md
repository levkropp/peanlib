# Signed Rat cross-product order

RatOrderBridge.lean gives full-domain, constructive semantic equivalences of the actual Rat.blt and Rat order relations to integer signed natural cross-products. It uses the axiom-free pinned Peanis.Analysis.Difference integer algebra and the previous normalized Rat core bridge. All signs, zero numerator, positive denominators, the Boolean branch shortcuts, and the multiplication fallback are handled explicitly; there is no restriction imposed on source Rat quantifiers. The natural numerator NNRat specialization uses the previously audited normalized NNQ subtype and the complete Rat order semantics.

Ten PA certificates verify strict-vs-weak order, sign/zero, comparison to denominator/one, nonnegative rational cross-product comparisons, nonpositive canonical zero, and natural nonnegativity. There are 14 exact Mathlib matches, including the original Rat sign and denominator comparisons and NNRat order/coercion laws, with original type dependencies recorded separately from independently checked, empty-axiom proof values. Exact source types are confirmed by the fresh imported normalized proof's kernel conversion and typed-let assignment where needed; direct raw-clean records use a separate direct fresh check. RawSourceAudit.lean and RawSourceAudit.log independently scan the original pinned Mathlib source types.

Reproduce against the pinned Peanis/Lean and Mathlib workspaces:

    node survey/rat-order/generate.mjs
    python survey/rat-order/exact.py

The Lean bridge compilation requires the pinned Peanis.Analysis.Integers module built at PEANIS_ROOT/.lake/build/lib/lean.