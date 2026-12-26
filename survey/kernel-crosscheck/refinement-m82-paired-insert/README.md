# M82: paired-word table insertion mathematical correspondence

This milestone links the exact prior abstract M78 `TableState` and `sourceInsertAt` definitions to the M79–M81 mathematical paired-word storage, lookup, rehash, and growth modules. The reproducible checker regenerates every exact prior dependent source slice from its pinned full-source and slice hash before compiling all modules in official stock Lean 4.33.1.

The five independently checked statements establish:

- encoding an abstract table produces a valid paired-word representation;
- under that representation and an in-range insertion index, both the no-growth write and threshold-triggered growth branches return precisely the encoded result of the prior abstract insertion (including failure behavior);
- matching successful results satisfy the new table representation relation;
- a successful insertion keeps the exact word count appropriate to its resulting capacity; and
- insertion increments the stored length by one whenever it returns a result.

`StockProof.log` discloses all standard metatheory dependencies, without custom or admitted axioms. `SourceBinding.json` binds the exact source proofs and previous checked records. Reproduce with `node survey/kernel-crosscheck/refinement-m82-paired-insert/check.mjs`. Only these five new theorem statements are counted here.

This is a mathematical source-model composition; it does not verify native Rust execution, allocation, compiler behavior, decoding or full kernel acceptance. It adds no Mathlib coverage credit and makes no change to the production stock-Lean gate.
