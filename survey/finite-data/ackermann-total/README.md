# Ackermann totality and functionality in Peano arithmetic

This is a foundational PA construction, not an additional Mathlib theorem slot. The related three exact source entries are `ack_zero`, `ack_succ_zero`, and `ack_succ_succ` in [the recurrence cohort](../ackermann-recurrence/evidence-fragment.json).

The construction represents a finite evaluation DAG by a beta-coded table of rows `(m, n, z)`. Each noninitial row must justify itself by one of the three Ackermann recursion rules using strictly earlier child rows. The final row is the result. The graph is a first-order formula over natural numbers, built using addition, multiplication, equality, quantification, and logical connectives; no Ackermann function symbol or assumed external computation is added to PA.

Four independently replayable components:

1. [Concatenation](../ackermann-concat/receipt/Replay.lean): arbitrary finite beta tables can be concatenated.
2. [Rows](../ackermann-rows/receipt/Replay.lean): append/copy of three-cell rows, functional uniqueness, and shifted suffix arithmetic.
3. [Graph](../ackermann-graph/receipt/Replay.lean): validity under concatenation/append, and inversion of all three evaluation rules.
4. [Totality and functionality](receipt/Replay.lean): graph construction and inversion, then nested PA induction proving `∀ m n, ∃ z, Graph(m,n,z)` and uniqueness of the value. The classical PA formula is exported through Peanis's zero-axiom negative translation.

The native Lean interpretation in [ScopeAckermannGraph.lean.inc](../../ScopeAckermannGraph.lean.inc) relates the coded graph to a reconstructed zero-axiom well-founded function, which is kernel-definitionally equal to the actual native Mathlib Ackermann function. The original recurrence theorem types are independently checked with a typed-let assignment and their raw host type dependencies are disclosed separately.

The independent stock Lean 4.33.1 replay and SHA-256 results are retained in [IndependentStockReplay.json](IndependentStockReplay.json). All four canonical receipts produced their six expected zero-axiom declarations. Each `receipt/` has the complete PA task, proof, evidence and standalone Lean replay; from the repository root:

```sh
lean survey/finite-data/ackermann-concat/receipt/Replay.lean
lean survey/finite-data/ackermann-rows/receipt/Replay.lean
lean survey/finite-data/ackermann-graph/receipt/Replay.lean
lean survey/finite-data/ackermann-total/receipt/Replay.lean
```

The [detailed construction and immutable file hashes](Construction.md) also document the independent PA lower-bound and monotonicity construction and the combined receipt supporting [25 further exact Ackermann source theorems](../ackermann-bounds/evidence-fragment.json). The [rank-three](../ackermann-rank3/evidence-fragment.json), [composition and square-growth](../ackermann-advanced/evidence-fragment.json), and [pairing growth](../ackermann-pair/evidence-fragment.json) cohorts add five more original source slots, for 33 exact arithmetic declarations in these cohorts. The separate Mathlib primitive-recursive class/proof statements are not credited here.

The totality proof is a known PA result. Here it is a machine-checked arithmetic graph construction supporting exact native source ports, not a claim of new pure mathematics or of proving every computable function total in PA.
