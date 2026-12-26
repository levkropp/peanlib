# M81: paired-word rehash and growth mathematical correspondence

M80 connected its physical word-array probe to the exact projected M78 lookup model. This milestone extends that link across rehashing and capacity growth. The checker regenerates the exact prior M78 `writeSlot`, `rehashOne`, `rehash`, and `grow` mathematical definitions from pinned source slices, regenerates M80's checked projection, and compiles all preceding modules before the five new proofs.

- A single array rehash insertion is exactly the encoding of the abstract rehash result, including the no-op on an empty pair and failure cases.
- A complete finite rehash over a list of entries preserves this equality inductively.
- Array growth, which reads all old in-range entries and reinserts them in a doubled empty table, exactly matches the original abstract `grow` definition.
- A successful concrete and abstract growth pair satisfies the array representation relation, with exactly twice the new capacity in words.

All five new statements independently passed official stock Lean 4.33.1; the complete standard metatheory dependencies appear in `StockProof.log` (no admitted or custom axioms). `SourceBinding.json` binds the previous model and exact source slices. Run `node survey/kernel-crosscheck/refinement-m81-paired-rehash/check.mjs` to independently rebuild from source. No previous theorem is counted twice.

The mathematical array model does not verify Rust allocation, actual memory layout, decoded binary input, any executable or compiler, or the full kernel acceptance judgment. There is no production switch and no PA source coverage credit.
