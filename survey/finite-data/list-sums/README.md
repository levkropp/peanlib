# General finite Nat list sum interpretation

The earlier finite interval entries were explicit arithmetic sequences. This
tranche introduces a general finite-list interpretation: **every** finite
Lean Nat list (or arbitrary function restricted to a finite prefix) can be
represented by a double-negative existential Gödel β code. The extension
primitive is the ordinary PA theorem `beta_append` from the pinned Peanis
framework, bundled with each independently verified trace law. The Lean
comparison never extracts a classical witness or assumes a global choice
function: it consumes the unconditional negative translation via its
continuation and eliminates the table existential only to a stable final
natural equality or inequality.

`ScopeListSums.lean.inc` defines the negative cell/table graph, audits
uniqueness of the value at each live index, and proves `tableExists` by a
constructor/length induction using the certified extension law. A prefix scan
is proved to correspond to the ordinary list fold by recursive equations.
The exact port types use an explicit `Nat.add`/zero fold instead of the current
Mathlib Nat additive-monoid Zero instance which depends on `propext`. The
fresh exact check converts the normalized theorem type to the unmodified
source type in the kernel, and the saved ordinary theorem has zero axioms.

The first two targets prove constant-trace multiplication and the lower bound
on a sum of positive natural entries. Their own PA proofs carry the trace
induction, not just a list-level Lean proof or an arithmetic tautology.

Reproduce in a fresh stage with the pinned Peanis and Mathlib checkouts:

```sh
node survey/scope-list-sums.mjs .work/recheck-list-sums scope_list_sum_const scope_list_length_sum
node survey/scope-list-sums-compare.mjs .work/recheck-list-sums
node survey/scope-list-normalization.mjs .work/recheck-list-sums sum_const length_sum
node survey/scope-list-sums-ledger.mjs
```

The generator can additionally select the later `scope_list_*` offset and
fold-mod trace targets (see the separate `list-fold-more` evidence tranche).
The ledger builder validates but never modifies the primary evidence ledger.

The separate normalization audit is required for source credit: it records the
complete raw source-type axiom closure, freshly checks typed assignment at
the original type with the kernel, and retains the exact zero-axiom saved
theorem audit report. Direct raw-axiom-free imports remain direct.

