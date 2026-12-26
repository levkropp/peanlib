# M43 — Universal source-linked metadata lemma, not full kernel verification

Pinned implementation: vjeux/slean a4a914958b8daf0f66f02625f6a7455b61d6ac00 (v4.33.1-slean.1.16.0).
Checked with official stock Lean 4.33.1, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6.

## What is proved

`proof/Metadata.lean` is a universal finite-syntax proof (not enumerated traces). 
- `nativeRange_make`: packing then decoding gives exact capped range; the first collision is 2^31 - 1, not 2^31. The sentinel means an unbounded conservative range. `word_make_refines`, `word_range_refines`, and `native_word_range_exact` prove the same result for actual finite-word width semantics (8/16/32-bit modeled fields), including OR/mask and truncation. No native arithmetic oracle.
- `build_range_covers`, `range_zero_implies_scoped`: structural induction over every expression shape including let, binders, projection and mdata. Even maximum u32 de Bruijn indices cannot become falsely closed after packing or binder subtraction.
- `build_features`: exact independent semantic occurrence flags for free variables, expression metavariables, level metavariables/parameters and own free variables across all expression constructors. `level_bits_sound`, `level_list_bits_sound` establish exact universe-tree and universe-list occurrence flags. Expr sort and const level-bit inputs are provided by these child results.
- `check_closed_sound` proves closure, no expression or universe metavars, no free vars for all trees built in this model.
- `word_closed_refine` proves finite-word check refinement, and `closed_word_sound` explicitly lifts that result to an arbitrary observed word row with `ReadbackAgreement` (flags and range must agree with the model's build of the actual tree) and a valid non-NONE presence marker.

All theorem axiom reports in `proof/Metadata.log` contain only standard propext/Classical.choice/Quot.sound; no sorryAx, native_decide, bv_decide or custom assumptions. These are stock Lean metatheorems, not PA theorems. Structural proofs are universally quantified, not samples. Actual Rust source is not changed.

## Source linkage and boundary

`source_tie.py <pinned-source-dir>` checks exact commit and working-file bytes against git blobs, parses twelve real source constants, and reproduces the immutable `SourceTie.json` with exact SHA-256 of five complete source files and twenty-five entire functions. Its mapping inventory includes the real LevelNode and ExprNode build branches, pack/decode/flag methods, level list accumulation, and actual Vk::check_closed; it also includes the bulk loader and Frozen validation as explicitly UNVERIFIED boundaries. The Lean definitions are a reviewed metadata projection of those exact Rust expressions, not a machine-verified general Rust translation. Small/big Nat and nondep let differ in the private extra bit but not flagged metadata; free variable ownership is the Boolean derived from the actual native FOREIGN_FVAR bit test. In this model raw level flags are input to the expression node builder, linked by the separately proved level tree/list lemmas. The actual level list hash iterator must consume all input. IDs and cold fields are outside this metadata projection.

`WordPacked` is a mathematical fixed-width model; it does not prove Rust layout, pointer reads, actual source-to-binary compiler refinement, unsafe code or concurrency. The final theorem states its precise readback agreement premise; it does not prove that actual stores maintain that premise. `Frozen::validate` checks reference existence, not all metadata semantic invariants, and is not a substitute. An unverified Rust-to-Lean mapping, memory readback/publication, and iterator consumption remain explicit. No native binary or production reliance is authorized.

## Reproduce

Run `bash verify.sh /path/to/pinned-slean-source /path/to/official/lean`. The script checks source identity, official toolchain version/commit, stock proofs, and audited theorem dependency allowlist. Keep no compiled objects. This is a source-only result.

## Full-implementation proof roadmap

The precise end goal is an accepted checked declaration/environment under the exact slean executable and any valid supported axiom-free input, implies acceptance by the stock Lean 4.33.1 checker of the identical decoded declaration and environment, with no extra logical axioms or unproved safety hypotheses. For full behavioral equivalence, also show accepted stock valid inputs accepted by slean or explain declared resource rejection separately. A semantic-model proof alone is insufficient. Need both kernel rule refinement and extracted/executed source correspondence (including environment/binary identity). Prior finite stock agreement and trace transport do not establish it.

See `Obligations.md` for remaining case families. M43 closes local mathematical metadata algorithms only, with no full-kernel or speed result. It is deliberately a general prerequisite rather than further Peanis-only traces.
