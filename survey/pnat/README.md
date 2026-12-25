# Positive natural numbers (PNat): PA-backed exact Mathlib imports

This is a supplemental proof lane. The pinned Mathlib source revision is
`0df444a360eaa60ab8c11dca51a86af692955474`, the Peanis checker pin is
`eeb77c79c5cb80abfa709301af9cc02f0c346081`, and Lean is 4.33.1.

A positive number is represented by its natural predecessor `a`, with decoded
value `a.succ`. This is a full-domain representation rather than a finite
specialization: the Lean `eta` proof in each comparison file covers every
`PNat` argument. All arithmetic tasks are universally quantified over the
natural coordinates. The positive-factor divisibility formula relates the
existence of a positive multiplier to an ordinary natural multiplier when the
inputs are positive. It does not replace the operation with a weaker finite
problem or assume a stronger theorem than needed.

There are 21 immutable PA tasks (the `pins` directory contains their original
three-field task forms). Each receipt directory has a complete PA certificate,
standalone replay, ordinary arithmetic statement and zero-axiom verification
receipt. One arithmetic task can legitimately account for multiple distinct
Mathlib source aliases, such as a binary equivalence and the corresponding
injectivity or monotonicity statement. Those aliases are counted separately
only after their exact source types have been compared.

For comparison, proof-valued typeclass instance fields in `PNat` order and
numeral operations can introduce `propext` in the *spelling of the source
type*. `ScopeExact.lean` uses the explicit Nat-coordinate type, which the Lean
kernel verifies is definitionally equal to the imported original source type.
No `Classical.choice`, `propext`, `Quot.sound`, source theorem invocation or
extra premise is admitted by the alias audit. `CheckScopeImport.lean` repeats
source type equality and the empty axiom audit after a fresh module import.
The supplemental ledger `ledger.json` lists only exact ports that passed both
checks; uncounted PA receipts are kept separate.

## Reproduce

Build the pinned Peanis checkout and set `PEANIS_ROOT` to its directory. Use
Lean 4.33.1 and Node 22 or newer. Run from the Peanlib root:

```sh
node survey/pnat/generate.mjs
```

The generator preserves existing immutable task pins and does not silently
overwrite existing receipts. For a fully fresh reproduction, copy the recipe
and pins into a new isolated Peanlib worktree with no receipt subdirectories.
The verifier independently runs Peanis kernel checking, stock Lean standalone
replay, and the ordinary arithmetic interpretation. Each receipt includes
its task/proof/replay hashes.

Set `MATHLIB_WORKSPACE` to the pinned Lake project whose `lake env` loads
Mathlib, and `MATHLIB_ROOT` to its pinned Mathlib checkout. Then invoke:

```sh
python -B survey/pnat/exact.py
```

This checks every source alias at the full elaborated Mathlib type, audits
all axioms, builds its module and repeats the checks in a fresh import. It
writes exact-source results to the fragment `survey/pnat/ledger.json`. Build
outputs and audit logs stay under `.work/pnat/` and are not integration
artifacts. The existing `tools/scope-coverage.mjs` validator can consume the
ledger once its entries are merged into the owner-maintained combined ledger.