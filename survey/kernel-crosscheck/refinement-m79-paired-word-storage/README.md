# M79: exact paired-word array representation and bounded probe refinement

M78 checked the bounded slot-level source model for the pinned implementation. This increment makes the interface between that abstract slot function and an explicit finite array of contiguous 32-bit word pairs mathematical and machine-checked. The previous model and source-pin manifest are hashed in `SourceBinding.json`.

`PairedWordStorage.lean` proves the following for arbitrary finite capacity and slot contents:

- Encoding has exactly twice the capacity in words, and every in-range pair reads the original slot.
- In-range pair updates preserve size, return the written pair, leave every other pair unchanged, and preserve the array-to-slot representation relation.
- An independently expressed recursive word-array probe returns exactly the abstract slot-probe result under that representation and an index-advance function closed within capacity. The theorem works for arbitrary hash and predicate parameters, and also after encoding or a valid write.

- The pair view is lossless: same bounded slot contents imply exactly the same word array; decoding and re-encoding a well-sized array is the identity; a valid write is equal to re-encoding the updated model.

All fourteen named statements were checked in official stock Lean 4.33.1. `probe_rep` is axiom-free. The other source-model results disclose the standard metatheory dependencies in `StockProof.log`, and have no custom or admitted axioms. This is a pure Lean storage/interface refinement, not a verification of Rust memory, the executable, compiler, or all slean typing/conversion branches. It does not establish full slean soundness, does not change Peanlib's verification gate, and adds no Mathlib coverage credit. Production remains stock Lean.

From the repository root, with official stock Lean 4.33.1 selected, run `node survey/kernel-crosscheck/refinement-m79-paired-word-storage/check.mjs` for the independently reproducible theorem and hash audit.
