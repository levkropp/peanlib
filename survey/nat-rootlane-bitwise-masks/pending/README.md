# Reviewed noncredit function equality slots

* `Nat.bit_false` and `Nat.bit_true` are definitionally reflexive function equalities in the pinned Mathlib source. Their complete pointwise PA evidence is already present as exact `Nat.bit_false_apply` and `Nat.bit_true_apply` slots (`survey/fin-linear/evidence/fin_b86962fbd657c1ce/evidence.json` and `survey/fin-linear/evidence/fin_5cb5ee040c497c6d/evidence.json`). The original whole-function equality slots are not counted here: a reverse bridge proving them by reflexivity while ignoring the PA proof would be vacuous under the current exact policy.
* `Nat.bitwise_swap` is a whole-function equality. `scope_bw_swap_pointwise` in this folder proves the complete arbitrary-Boolean-operation pointwise natural equality via PA, standalone stock replay and a zero-axiom Lean interpretation. It does not prove or claim the original source whole-function equality; that exact bridge remains pending rather than importing function extensionality/Quot.sound.

No source coverage credit is assigned to this folder.
