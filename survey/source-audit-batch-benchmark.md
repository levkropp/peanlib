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
