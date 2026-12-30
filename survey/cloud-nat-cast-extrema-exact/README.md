# Exact PA-backed natural cast extrema and absolute values

Four original Mathlib source types checked against pinned stock Lean. Min/max follow native natural comparison branches and use the already PA-verified finite index transport for the natural cast's monotonicity, preserving the supplied generic semiring, LinearOrder and strict-order laws. The absolute-value cases consume the PA-backed nonnegativity proof, and construct the lattice supremum bound using the supplied ring's negation and additive-order laws. Supplied projections avoid unnecessary host axes; all saved proofs zero-axiom, actual raw propext types disclosed, full fresh typed-let and opaque-source exclusion passed. The unverified truncated-subtraction candidate has been removed and does not receive credit.

No canonical coverage mutation before fresh deduplication and publication.
