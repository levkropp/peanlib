# PNat prime, capped subtraction and positive division

This third independent positive-natural tranche contains 28 exact Mathlib source matches from 20 immutable PA tasks.
The full PNat subtype (all positive natural numbers) is represented by its
natural value. The released Peanis checker is pinned to
`eeb77c79c5cb80abfa709301af9cc02f0c346081`, Mathlib to
`0df444a360eaa60ab8c11dca51a86af692955474`, and Lean to 4.33.1.

The exact-source work covers:

- primality and non-unit consequences, explicit PA proofs of primes 2, 3,
  and 5, and the full divisor characterization;
- the positive cap sending natural zero to one, predecessor/successor
  identity, and PNat's truncated subtraction (which returns one instead
  of zero), including cancellation/bound laws;
- the positive remainder convention, with whole modulus and decremented
  quotient when the ordinary remainder is zero, its decomposition and
  bounds, divisibility, and exact quotient multiplication.

`generate.mjs` pins and checks ordinary PA certificates. All `receipts/`
contain the original task, complete proof, standalone Lean replay,
verification receipt, and ordinary natural arithmetic interpretation.

`ArithmeticBridge.lean` reuses the prior `survey/pnat-gcd/GraphHost.lean`
and `Bridge.lean` stock natural graph witnesses; those source modules are
required when reproducing this tranche. Its `PrimeView.lean.inc` content
normalizes only the proof fields of the natural monoid, as in the existing
canonical Peanlib prime comparison; Lean verifies exact definitional
conversion to the full Mathlib source type. The normalized capped
arithmetic definitions express the actual source operation, and division
uses `PNat.mod` and `PNat.div` directly (not a projection-commuted variable
match, which Lean need not treat as definitionally equal).

Only actual source operation definitions, gate-free arithmetic graph
witnesses and PA-derived arithmetic theorems participate in alias proofs;
no imported source theorem being ported is invoked. `ScopeExact.lean`
checks equality of the imported full source type to each saved alias and
audits the alias for zero axioms. `CheckScopeImport.lean` repeats both
checks after compiling and importing the alias module. The supplemental
ledger contains only exact source names with both audits completed.

## Reproduction

Build the clean pinned Peanis checkout, set `PEANIS_ROOT` to it, and use
Lean 4.33.1 and Node 22+. Run from Peanlib root:

```sh
node survey/pnat-arith/generate.mjs
```

The generator never replaces existing pins or replay receipts. Use a new
isolated worktree with the same recipe and pins but no existing receipt
folders for completely fresh PA verification. `MATHLIB_WORKSPACE` must
identify the local pinned Lake project containing Mathlib and
`MATHLIB_ROOT` the corresponding Mathlib checkout. Then run:

```sh
python -B survey/pnat-arith/exact.py
```

The comparison driver rebuilds its shared helper modules, compiles each
standalone PA replay and arithmetic sidecar, checks every exact source alias
and its axiom set, and independently repeats both checks after a fresh
import. All compiled Lean files and diagnostic logs remain in `.work/`.
The generated `ledger.json` is a supplemental fragment; the parent merges
its entries into the owner-maintained combined coverage ledger.