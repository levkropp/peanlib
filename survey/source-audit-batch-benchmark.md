# Shared strict supplemental source audit benchmark

`node tools/benchmark-source-audit.mjs` compares the individually loaded exact
certificate metadata and actual artifact text for 20 pinned Mathlib source
slots against the new in-memory batch of the same exact slots, including two
actual formally composed PA proof DAGs. The full result objects must be deeply
equal, including the unmodified proof, replay and composition bytes. The batch
shares a single current catalog/coverage audit, and retains individual receipt
and composed-proof verification; it has no persistent cache.

One Windows run on the 5,384-source ledger, with other stock proof work
concurrently active, measured 22.2613 s individually and 2.1633 s batched
(10.29x faster). An actual 96-source release host-record audit completed in
6.1869 s with all 96 records accepted, 9 primary PA groups, 3 composed groups,
32 component receipts, and no errors. This is a single audit-layer measurement,
not a speed claim about PA proof generation or stock Lean kernel verification.
No source coverage or native checker authority is granted by this optimization.

## Parallel independent stock replays

The optional `PEANLIB_COMPOSED_JOBS=1..4` setting bounds the number of separate
stock Lean compilations for canonical component modules that import only the
verified common `Replay` anchor. The default is one. Modules with other import
shapes run in dependency order; formal support modules and the final discharged
derivation always run in order. Every emitted component is still checked and
its zero-axiom declarations audited; all started children settle before cleanup.

A subsequent Windows release used `PEANLIB_COMPOSED_JOBS=3` and
`audit-source-certificates.mjs --mode pa-replay --name Nat.eq_sq_add_sq_iff
--name Nat.factorization_choose --jobs 2`. It independently checked the complete
16-component two-squares PA derivation plus the separate full Kummer PA graph
in 173.92 s wall time, with both replays accepted and no failures. This is an
observed combined run, not a matched sequential speedup comparison.
