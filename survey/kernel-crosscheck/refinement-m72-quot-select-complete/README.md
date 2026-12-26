# M72 incremental quotient source-model selection and abstract normalization

This incremental stock Lean proof extends M71's authenticated pre-reduced quotient selection. `QuotSelectComplete.lean` proves exact spine reconstruction for arbitrary application lists, completeness of the quotient source-model selection under its explicit argument and constructor preconditions, and the exact iff characterization of successful selection (including all trailing applications).

`QuotAfterNormalize.lean` then explicitly represents the source operation of normalizing the major before recognizing its constructor: it proves soundness, completeness and an iff characterization conditional on a supplied abstract normalization result, plus exact specialization to the pre-reduced model when the normalizer is the identity. This separates the missing native normalization correspondence from the fully checked argument-selection reasoning.

After replaying M71 with its pinned source and Lean4Lean prerequisites, check `QuotSelectComplete.lean` as a stock Lean 4.33.1 module and then `QuotAfterNormalize.lean` with that module on `LEAN_PATH`. The included fresh stock logs record all seven actual declarations and their disclosed standard stock metatheory dependencies (`propext`, with `Quot.sound` for the remaining six).

These are only pure source-model theorems; they do **not** establish the correctness of the native Rust executable, heap or cache, native weak-head normalization, full kernel soundness, or the no-axiom Peanis target boundary. Production remains stock Lean. These proofs do not authorize switching to slean or claiming a speedup. The M71 pinned slean revision and source grammar validator are unchanged.
