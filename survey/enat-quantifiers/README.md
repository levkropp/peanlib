# ENat first-order quantified full-domain characterizations

This independent tranche uses the proven bijection in
`survey/enat/SentinelBridge.lean`: any natural sentinel represents exactly one
extended natural, 0 for infinity and n+1 for finite n. Arbitrary ENat
quantifiers therefore range over all ordinary natural codes, not just finite
values. The ordinary Nat-cast quantifiers in source statements range over
all natural payloads, mapped to successor codes.

For example, the lower-bound relation between a Nat cast m and ENat code a
is `a ≠ 0 → m+1 ≤ a`. The antecedent is false for infinity, correctly making
every finite cast a lower bound of infinity. The full ENat order relation for
codes a,b is `b ≠ 0 → (a ≠ 0 ∧ a ≤ b)`. `QuantifierBridge.lean` proves
these relations are exactly equivalent to the actual pinned Lean ENat order,
by constructive finite/infinite cases and inductive WithTop order constructors.

The PA certificates prove non-top iff a successor-code witness exists; top iff
every natural cast differs, is less, or is a lower bound; a finite value has a
greater Nat-cast witness; bounded finite witnesses characterize inequalities
with Nat casts; and all natural-cast lower bounds determine ENat order and
equality. These are genuine full-domain first-order formulas, including both
quantifier directions and infinity. Bounded witness formulas are handled by the
general axiom-free PA arithmetic interpretation.

All source declarations use the pinned Mathlib source type as-is, with explicit
empty source-type axiom dependency arrays and independent fresh named
theorem assignments. No generic type specialization or higher-order predicate
quantification contributes coverage. All proof generation, kernel checks and
replays use released Peanis and stock Lean 4.33.1.

## Reproduction

From the clean pinned repository and built Mathlib/Peanis workspaces:

```sh
node survey/enat-quantifiers/generate.mjs
python -B survey/enat-quantifiers/exact.py --bridge
python -B survey/enat-quantifiers/exact.py
```

The previous ENat package includes the pinned source dependency scan and the
base sentinel bridge. Independently compile the bridge modules with the pinned
Mathlib search paths, and each standalone Replay with empty Lean search paths.
Compile its Arithmetic sidecar, then compile the exact source module and run
the fresh import file using the private bridge directory and pinned Mathlib
imports. Follow the exact paths/hashes in entries.json.

