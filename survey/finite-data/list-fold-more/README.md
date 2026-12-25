# General finite Nat list folds, continuation

Building on the finite `beta_append` interpretation in `../list-sums`, the
PA offset and modular trace laws quantify over actual finite sequence codes,
not Lean list syntax. The bundled PA append law is used to prove existence of
trace codes under the negative translation; the comparison only consumes
these continuations to produce stable final natural equalities/inequalities.

The offset-law induction proves that two sum traces starting at `h` and `0`
and advancing by identical increments continue to differ by `h`. It yields
the exact head/tail sum, head lower bound, and subtraction characterization.
The modular trace induction proves congruence of every pair of accumulator
values under corresponding remainder-related inputs, for both addition and
multiplication. The final equality of remainders follows from the already
proved PA modular graph equivalence. The exact Lean interpretation uses the
explicit Nat add/zero and mul/one folds so host typeclass proof fields do not
introduce `propext`; the original Mathlib types are verified by kernel
conversion on fresh import. The PA remainder graph orientation is interpreted
in `ScopeListModPA.lean.inc`.

Reproduce from the repository root, using the pinned checker and Mathlib
workspace and a new output stage:

```sh
node survey/scope-list-sums.mjs .work/recheck-list-fold-more scope_list_head_tail_sum scope_list_head_le_sum scope_list_tail_sum scope_list_sum_mod scope_list_prod_mod
node survey/scope-list-fold-more-compare.mjs .work/recheck-list-fold-more
node survey/scope-list-normalization.mjs .work/recheck-list-fold-more head_tail_sum head_le_sum tail_sum sum_mod prod_mod
node survey/scope-list-fold-more-ledger.mjs
```

`--offset` on the ledger builder validates only the three earlier completed
offset-family exact ports. Both builders accept already integrated identical
evidence and reject conflicts; neither edits the primary ledger.

The separate normalization audit is required for source credit: it records the
complete raw source-type axiom closure, freshly checks typed assignment at
the original type with the kernel, and retains the exact zero-axiom saved
theorem audit report. Direct raw-axiom-free imports remain direct.

