# Full PA rank/unrank formulation of the derangement count theorem

Source: pinned Mathlib card_derangements_eq_numDerangements (the entire original
universe-polymorphic statement for an arbitrary finite type with decidable equality).
This is a checked semantic equivalence only, not an exact import of the host source
type. The semantic correspondence explicitly uses the ordinary Mathlib host axioms;
the first-order PA target, total enumeration graph, and target projection are axiom-free.

## Arithmetic representation

A derangement of zero points has one empty rank; there are no derangements of one point.
To rank a derangement of n+2 points, remove the distinguished point. Its image chooses
one of n+1 labels. A two-cycle with the distinguished point leaves a derangement of
n points; otherwise removing it and reconnecting the cycle leaves a derangement of
n+1 points. The actual finite native bijection derangementsRecursionEquiv implements
these cases. The omitted label is relabelled explicitly by finSuccEquiv', rather than
asserting an arbitrary cardinality isomorphism.

Let E(0)=1, E(1)=0 and E(n+2)=(n+1)*E(n)+(n+1)*E(n+1).
For a label a<n+1, left rank b<E(n) maps to (E(n)+E(n+1))*a+b;
right rank b<E(n+1) maps to (E(n)+E(n+1))*a+E(n)+b. Unranking is quotient/remainder
by the row size followed by the explicit sum split. The PA task proves both branch
bounds, total partition coverage (including the empty-row case) and uniqueness;
the native row equivalence uses these actual PA bounds, uniqueness and surjectivity
proofs, and an explicit quotient/remainder inverse. The proof constructs recursive
rank/unrank for all Fin n before transporting arbitrary finite alpha using
Fintype.equivFin alpha and Equiv.derangementsCongr.

EnumG is a finite Goedel beta-table graph for the product-sum enumeration recursion.
DerG is the independently defined native derangement number graph with recurrence
D(n+2)=(n+1)*(D(n)+D(n+1)). The first-order PA target is:

    forall n e d, EnumG(n,e) -> DerG(n,d) -> e=d.

The PA proof establishes totality of each graph and derives equality of their values
by converting the product-sum recurrence and using graph functionality. The native
host separately realizes each graph and proves both directions between the whole
actual Mathlib statement and this coded PA target. A separate fresh kernel typed
assignment checks the precise raw theorem type and audits opaque-inclusive transitive
dependencies so the original source theorem is never used in its proof.

This ranking representation is a recursive enumeration of every actual derangement,
not a proof about only selected finite instances. It does not claim an independently
proved equality for a brute force radix-digit tally; such an alternate finite
representation is separate research. No exact-coverage credit is claimed.

## Reproduction

verify-stock.ps1 -MathlibWorkspace <pinned Mathlib workspace> verifies source-only
hashes, pinned Lean and Mathlib, standalone PA replay, actual original raw source type,
host rank construction, the zero-axiom coded target projection, both equivalence
directions, and the fresh dependency gate. plan-rank.mjs <stage> reconstructs the
entire PA task from the repository arithmetic calculus. It generates ordinary PA
proofs, not a computation-specific assumption.
