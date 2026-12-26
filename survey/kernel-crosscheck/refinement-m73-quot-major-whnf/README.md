# M73 (candidate): concrete, typed, quotient-major cold head-beta normalization

This addition to M71 makes one previously abstract reduction concrete and
fail-closed on the independently checked syntax model, using the already
source-pinned M65 BulkBeta and M68 BetaCheck. Successful checkedBulk steps
must have a positive raw peel count, the exact pinned source model output
(sourceBulkBeta under identity readback substitution), and exactly the same
result from independently typed betaMany. A result is returned only at a
saturated Quot.mk head with one universe and three arguments, independently
inferred at the requested common type.

Universal theorems: checked_bulk_source (exact bulk result and typed result
identity); checked_bulk_sound (typed definitional equality); ctor_shape_exact
(exact three-argument constructor decomposition); ctor_whnf_sound (typed
definitional equality and exact constructor output); ctor_whnf_trace and
cold_path_replay (successful normalization iff the explicit bounded,
constructor-terminating checked cold path). All standard Lean proof axioms
are printed; no sorry, custom axioms, or native_decide.

Actual independently checked quotient environment from M71: a single and a
nested lambda redex reducing to the real Quot.mk shape in open liftCtx.
Fuel exhaustion, wrong type and non-constructor major all reject. These are
model fixtures, not native Rust experiments.

SourcePins.json pins the actual release a4a914958b8daf0f66f02625f6a7455b61d6ac00
whnf.rs including the cold head-lambda dispatch, raw beta and quotient major
selection. check_source.py verifies the exact file and source spans. It is
not a proof that the native binary executes these semantics. We assume
faithful raw value/head/spine/closure and level readbacks, identity substitution
for the fully read-back head, and authenticated declaration metadata and
environment. In particular the real whnf also has native, delta, zeta,
projection, recursion, memo, and error/resource branches, none certified by
this restricted procedure. The theorem does not establish completeness,
general Rust WHNF correctness, dependent transport of the surrounding
quotient application's type, or compiled binary equivalence.

Reproduce using official stock Lean 4.33.1, against the already built
cumulative Lean4Lean/M71/M65/M68 modules:
  LEAN_PATH=<compiled cumulative proof paths> lean -o QuotMajorWhnf.olean QuotMajorWhnf.lean
  python check_source.py <pinned slean checkout>
The optional run.sh is the precise command used in the existing cloud
workspace. No changes to Peanlib or Peanis production code.
