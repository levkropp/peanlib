# Bertrand's postulate: unconditional first-order PA certificate

The stock Lean 4.33.1 kernel independently accepted all 13 complete PA
component receipts, the exact mixed-prelude helper, and the final unconditional
Derives proof. Eight declarations (including full exact target, scoped
first-order PA derivation and negative export) have zero Lean axioms. The
separate actual pinned Mathlib imports of Nat.exists_prime_lt_and_le_two_mul,
Nat.exists_prime_lt_and_le_two_mul_eventually, and Nat.bertrand all have
kernel-defeq exact source type, independently typed imports, and zero saved
proof axioms. The raw source-type dependency propext is disclosed explicitly.

The large-case proof uses integer arithmetic: the central binomial lower
bound; support truncation of its prime-power product; beta-coded total
finite product and shifted primorial traces; actual induction bounds;
prime-product bound by powers of 4; and four exact cases of the integer
exponent inequality, with square-root and quotient/power graphs. The small
case constructs a prime window below the threshold. The closed PA target is
forall n, n != 0 implies there exists prime p with n < p <= 2n.

All conditional component formulas are discharged by checked Derives.app
rules, with explicit PA permission evidence. The target equality is rfl
against independently rendered arithmetic syntax. Both the exact target and
the derivation are checked, not merely an asserted host statement.

The mixed stock-prelude composition is narrowly pinned: a byte-identical
25389-byte PA core, exact prelude hashes, original replay blocks with only
namespace substitution, and the verbatim official legacy ReplayBlock helper
with fixed actual zero-axiom audits.

Reproduce with generator/render-composed.py and generator/compile-composed.py
against official Lean 4.33.1. Compile the previously published namespace-
isolated KummerValReplay, KummerValBridge, KummerValExact from
survey/nat-kummer-factorization-exact/val, then BertrandConclusionBase and
BertrandExact with the pinned Mathlib imports. Compile the three actual
FreshBertrand modules. All stored final audit logs came from actual stock
stdout. Compiled objects are not published. Run package-bertrand-full.mjs
against the pinned workspace to regenerate the exact evidence fragment.
