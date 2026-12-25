# PNat gcd, lcm and coprimality: exact PA-backed imports

This is the second independent positive-natural proof tranche. It reuses the
existing ordinary PA divisibility, greatest-common-divisor, least-common-
multiple, and coprimality relations (all quantified over natural numbers).
The full `PNat` subtype is represented by its natural value, with positivity
proved explicitly in the realizers. Neither finite bounds nor changed theorem
hypotheses are used. The Peanis pin is `eeb77c79c5cb80abfa709301af9cc02f0c346081`,
Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, Lean 4.33.1.

- `generate.mjs` independently verifies immutable PA pins and emits standalone
  receipts; pre-existing PA graph theorems are reused, and new combined PA
  proof trees use only the ordinary proof constructors and verified lemmas.
- `GraphHost.lean` is the project's existing stock-Lean `survey/Graphs.lean`
  with the `survey/Numbers.lean.inc` section inserted before the namespace
  closes. It checks all 90 graph interpretation lemmas with zero axioms.
- `Bridge.lean` gives the full positive-natural subtype witness, and actual
  gcd/lcm realization for the arithmetic graphs. It audits all representation
  theorems for zero axioms. It does not invoke the Mathlib propositions being
  ported. Normalized multiplication, divisibility, gcd and lcm definitions
  only avoid incidental proof-valued instance axiom dependencies; every alias
  in the ledger is checked by definitional equality to the original imported
  full source type, with no extra premises. Normalization does not reduce
  the mathematical domain.
- `receipts/` has original task, complete proof, stock-Lean replay, arithmetic
  sidecar and its verification receipt. `ScopeExact.lean` derives each exact
  source alias from `Replay.arithmetic` and the representation witnesses.
  `CheckScopeImport.lean` repeats original-type equality and the axiom audit
  after a fresh module import. `ledger.json` contains only completed matches.

## Reproduce

Set `PEANIS_ROOT` to the built, clean pinned checker checkout and use Lean
4.33.1 and Node 22+. From the Peanlib root:

```sh
node survey/pnat-gcd/generate.mjs
```

The generator retains existing pinned tasks and never overwrites an existing
receipt. To reproduce fresh receipts, use a new isolated worktree containing
the recipe/pins but no generated receipt folders. Set `MATHLIB_WORKSPACE` to
the pinned Lake project containing the Mathlib dependency and `MATHLIB_ROOT`
to the pinned Mathlib checkout, then run:

```sh
python -B survey/pnat-gcd/exact.py
```

The script rebuilds the graph and representation modules, compiles each PA
replay and ordinary arithmetic interpretation, checks source names at their
unmodified imported types, and checks those types again through a fresh import.
All .olean files and audit logs are confined to `.work/pnat-gcd/`, not source
integration artifacts. The completed supplemental fragment can be merged into
the owner-maintained ledger and checked with `tools/scope-coverage.mjs`.