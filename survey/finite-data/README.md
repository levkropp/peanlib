# Finite-data arithmetic comparison: natural interval lists

The `List.Ico a b` source object is `List.range' a (b-a)`. Its finite data
representation uses three natural parameters `a`, `b`, and `d`, with the
first-order subtraction graph

```
(a <= b -> a+d=b) and (b <= a -> d=0).
```

The live positions are precisely `i<d`; at position `i` the value is `a+i`.
This is a direct PA representation of each interval list and needs no list
sort, higher-order quantification, or choice. The Lean interpretation derives
length and indexing from the list recursion; membership is the bounded graph
`exists i<d, x=a+i` (both directions). The comparison layer uses this graph,
not the Mathlib theorem being ported. List pairwise tests and the filter walk
are interpreted using independent constructor recursions. The Boolean
membership interpretation uses `DecidableEq Nat` directly, rather than a
host `LawfulBEq` theorem whose typeclass instance imports extensionality.

## Scope and credit

The interval and filtering tranches provide 14 separately auditable PA
certificates. Every listed exact port must pass an independent standalone
Lean replay, then an ordinary arithmetic theorem sidecar, then exact kernel
conversion at the pinned Mathlib declaration type and a fresh Lean import.
Only these exact source names are eligible for supplementary coverage.

The initial tranche covers pairwise increasing order, no duplicates,
membership, excluded upper endpoint, empty intervals, a singleton successor,
and the empty iff characterization. The filtering tranche concerns preserving
or erasing intervals under upper and lower cutoffs, disjointness of adjoining
intervals, and the interval trichotomy. These results do not mark arbitrary
polymorphic list theorems as PA. General list encodings, rather than this
special-case arithmetic sequence graph, still need their own interpretation.

## Reproduction

From a clean checkout configured with the pinned Peanis and Mathlib versions
(`PEANIS_ROOT`, `MATHLIB_ROOT`, and optionally `MATHLIB_WORKSPACE`), execute
from the repository root:

```sh
node survey/scope-ico.mjs .work/recheck-ico
node survey/scope-ico-compare.mjs .work/recheck-ico
node survey/scope-ico-ledger.mjs
node survey/scope-ico-filters.mjs .work/recheck-filters
node survey/scope-ico-filter-compare.mjs .work/recheck-filters
node survey/scope-ico-filter-ledger.mjs
```

Use fresh stage directories. The certificate scripts accept individual IDs
following the stage directory; the comparison scripts accept individual
comparison keys. The ledger builders validate the resulting fragment via the
main coverage parser, permit already-integrated identical evidence, and
reject conflicting duplicate source entries. They do not edit the primary
source ledger; integrate the `entries` arrays from each tranche's
`evidence-fragment.json` explicitly after verification.
