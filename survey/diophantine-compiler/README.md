# Existential arithmetic-to-Diophantine gateway

This source-only Peanlib research component constructs native Mathlib Diophantine witnesses for expressions and existential arithmetic formulas. It is a reusable host bridge over independently checked ordinary PA certificate roots. It does not add an ACA₀ theorem registry, does not certify every host proposition as a PA sentence, and does not count as an additional exact Mathlib source port.

## Supported syntax

- Natural-number variables and constants.
- Addition, truncated subtraction, multiplication, total natural division and remainder (including divisor zero), and natural exponentiation.
- Equality, inequality, divisibility, modular congruence, conjunction, disjunction and existential natural-number binding.

The meanings are explicit recursive definitions. `Expr.compile` constructs a Diophantine graph for an expression; `Formula.compile` constructs a Diophantine predicate for a formula. For example, `positiveDivisorFormula` represents the existence of a positive multiplier `q` with `a * q = b`.

These are theorem constructors, not decision procedures. In particular, they do not decide existential truth or provide arbitrary complements, unrestricted universal quantification, or a full proof of the DPRM theorem.

## Reproduce the proof

Use the pinned stock Lean and Mathlib revision in Peanlib. Build the dependency modules from the verified Pell/Diophantine packet, then `DiophCompiler.lean` and `CompilerAudit.lean`. The audit requires zero saved axioms, opaque-inclusive reach to all four genuine PA certificate roots (square equality, quotient/remainder uniqueness, the Pell-characterization theorem, and the power-characterization theorem), and excludes the original Mathlib source proofs from the dependency closure.

The underlying PA certificates and the separate Lean type-comparison audits are retained in their original source records. The gateway does not change those certificates or their proof receipts.

Run from the repository root with the pinned dependencies already available:

```sh
MATHLIB_ROOT=/absolute/path/to/pinned/mathlib LEAN_BIN=lean bash survey/diophantine-compiler/verify-stock.sh
```

This checks the exact pinned source hashes and independently rebuilds each module in a new scratch directory. The large Pell roots can take several minutes to replay. The script leaves that separate build directory available for inspecting the logs.
