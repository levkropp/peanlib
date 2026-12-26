# M80: link the paired-word array representation to the actual prior IdTable model

M79 established the array-versus-slot representation, but its bounded probe had not been mechanically linked to the named M78 `RustIdTable.findLoop` and `sourceFind` declarations. This milestone closes that link at the **mathematical model** boundary.

The reproducible checker takes exact, hash-pinned source slices of the previously published `Probe.lean`, `ProbeCycle.lean`, and `IdTable.lean`. It recompiles the unmodified mathematical declarations from those slices, with only the surrounding imports and namespaces changed to isolate the pure model, and imports the byte-identical M79 module. It verifies five new stock-Lean theorems:

- the M79 slot probe is equivalent to M78's named bounded loop, after translating the two result constructors;
- the contiguous-word lookup equals M78's full bounded `sourceFind`, with its actual modeled home, advance, and capacity;
- a successful array lookup satisfies the independently checked M78 hit/vacancy specification;
- if an in-range vacant slot exists, the full-capacity array lookup terminates with a result;
- an in-range array write followed by lookup is equivalent to lookup in the updated abstract model.

All five new theorems were checked in official stock Lean 4.33.1. `StockProof.log` records their standard metatheory dependencies. The earlier projected declarations are not counted again. `SourceBinding.json` binds exact full source and extracted-slice SHA-256 hashes as well as both proof modules. Run `node survey/kernel-crosscheck/refinement-m80-paired-idtable-bridge/check.mjs` from the repository root to recompile and verify them independently.

This is **not** the native Rust memory, allocation, decoder, compiler, or whole-kernel acceptance theorem; stock Lean remains the production verifier, and this work adds no PA coverage credit.
