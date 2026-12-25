# M19: projections, actual shipped slean 1.16.0 source shape

Pinned upstream commit a4a914958b8daf0f66f02625f6a7455b61d6ac00.
Pinned official Lean metatheory 4.33.1, build 819816b2e0a3bf405af45ae5c7af2491d8f5bee6.
No production changes. No claim that the complete Rust kernel or executable is verified.

- source_tie.rs checks ordered source fragments in exact proj_field, proj_type,
  reduce_proj_core, emits exact source snippets and SourceProjection.lean.
  It is a narrowly reviewed source-model extractor, not a universal Rust
  semantics/verified compiler. Verify the three source files identical at pin.
- ProjectionSource.lean proves field selection equals actual constructor
  field after parameter prefix, out-of-range/wrong-structure rejection,
  usize addition safety on 64-bit hosts for u32 inputs, full source
  saturation/Prop guards, and previous-field dependent type substitution.
  The unread placeholder is proved irrelevant iff it cannot read index 0;
  ordinary prior projections remain as written, not implicitly reduced.
- ActualProjection.lean checks 8/8 axiom-free source stock rfl rules against
  primitive Expr.proj constructed directly from actual stock inductive/ctor
  metadata, complete constructor telescope and indexed actual field. Both
  exact types and definitional equalities are stock checked, including
  dependent Sigma.snd and Peanis.Sub.num/set. These are exact examples,
  not an exhaustive proof of all projections.
- Proofs use only standard metatheory axioms; no sorry.
- Remaining explicit boundary: actual Rust V-ID arena lookup and readback,
  inductive/constructor metadata and levels, WHNF, uses_arg correctness,
  is_prop correctness and actual source inst/mk_proj semantics, const loader,
  compiler/executable correspondence, String special excluded. The model
  proves the syntactic telescope path and guard success, not arbitrary
  dependent typechecking or general primitive projection reduction semantics.

Reproduction: build source_tie.rs with rustc --edition 2021; run with tagged
checkout path from working dir, verify SHA256 of exact source snippets.
Compile SourceProjection.lean, then ProjectionSource.lean under official
Lean with prior M15 ClosureSupport and Lean4Lean Typing.Basic dependency
(OLEANS only for checked prerequisites); ActualProjection.lean only needs
stock stable Replay prelude from M11 (no candidate-specific declarations).
Check logs and dependent axiom lists.