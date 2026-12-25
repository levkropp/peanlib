# Independent slean compatibility probe

**Release trust policy:** the official pinned Lean 4.33.1 implementation remains
Peanlib's verifier. Do not treat an alternative kernel's successful replay,
matching stdout, fuzz tests or a benchmark as a theorem of its soundness.

On 2026-12-25, in an isolated Linux x86_64 cloud workspace, we downloaded
[slean 1.16.0 for Lean 4.33.1](https://github.com/vjeux/slean/releases/tag/v4.33.1-slean.1.16.0), checked its release archive SHA-256, and left the
official toolchain and project pins unchanged. Three existing standalone
Peanlib proofs were checked twice per kernel in alternating order, with
SLEAN_CDN=0 and the exact same source bytes. All passed and emitted identical
zero-axiom audit stdout. The medium (153,593 bytes) and large (592,175 bytes)
replays were 1.97x and 2.00x faster; the small replay did not benefit.
The timing is exploratory: other proof workers were active, and the first
slean invocation may prime caches; two samples per toolchain are not a formal
statistical comparison.

The Peanis pin `eeb77c79c5cb80abfa709301af9cc02f0c346081` was separately
exported from Git into two pristine directories. Under each toolchain,
`lake build`, `lake env lean Audit.lean`, `node scripts/test-interface.mjs`,
`node scripts/test-self.mjs` and the 24-example CLI batch all succeeded.
The audit was byte-for-byte identical (1,076 project theorems with zero
axiom dependencies, 127 rule projections); the CLI batch reports were also
byte-for-byte identical. One clean build completed in 94.0s (stock) vs 22.3s
(slean), on the same cloud machine subject to workload variation.
The immutable timing and output hashes are in
[slean-1.16.0-benchmarks.json](slean-1.16.0-benchmarks.json).

To repeat the standalone comparison, separately provide both pinned binaries
without altering the project's toolchain configuration:

```sh
node tools/benchmark-kernels.mjs --stock /path/to/official/lean --slean /path/to/slean/lean
# Short focused sample (optional): --rounds 1 --file PATH/Replay.lean
```

The runner checks the versions and alternative marker, isolates LEAN_PATH,
and compares successful audit output hashes; it never alters evidence,
counts, installed toolchains or the existing verification gate. For a clean
Peanis build, use two independent source copies from the pinned revision,
placing only the corresponding toolchain's bin directory first on PATH.

## Formal assurance target (open)

A suitable acceptance-refinement theorem would state that for every allowed
closed proof and valid environment in the Peanis fragment, the actual slean
kernel accepting it implies a derivation of that very proposition in the
specified official Lean core theory, with no forbidden axiom dependencies.
A proof about a detached model of an algorithm is not proof about the shipped
Rust binary: the code-to-model refinement, import/serialization validation,
axiom-dependency audit, and build trust assumptions must be explicit. The
external verification can use standard Lean axioms without adding those
axioms to any PA certificates. Existing Peanis stock-checked soundness then
transfers relative to this refinement; neither a full independent consistency
proof of unbounded Lean nor a new proof of each old PA theorem is required.

This research is tracked separately from source coverage. The old stock gate
remains mandatory until the actual implementation guarantee exists. Related
work: [Lean4Lean](https://arxiv.org/abs/2403.14064) and the official Lean
reference on [independent external kernels](https://lean-lang.org/doc/reference/latest/External-Kernels/).

The [first refinement research milestone](refinement-m1/README.md) records
stock-kernel-checked model soundness lemmas for the universe-level guard and
the actual Peanis proof-term dependency inventory. Its source-execution
assumption is explicit and not yet discharged for the shipped Rust kernel.
Finite upstream trace tests passed but are not a universal correctness proof.

The [second milestone](refinement-m2/README.md) mechanically extracts a
pinned Rust universe-guard path and proves a checker-specific conditional
soundness theorem plus fail-closed validation of its modeled data. The
actual pointer/atomic arena invariant, broader type checker, extraction
trust and binary correspondence are still open. This is not a release gate.

The [third milestone](refinement-m3/README.md) contains an isolated research
patch to the actual Rust theorem guard, a source-tied checked model and
integrated tests. The modified prototype rejects malformed modeled rows and
conservatively declines on fuel exhaustion; it is **not** an upstream-ready
behavior-preserving full checker or proof of the shipped binary. Pointer and
publication semantics, intended data binding, full inferences and the
serialization/axiom closure acceptance path remain open.

The [fourth milestone](refinement-m4/README.md) separately implements a
restricted serialized-checking wrapper with complete offered-byte binding,
full declaration policy checks, a Rust-native source tie and formal
worklist/closure model proofs. It passes positive and negative real Rust
fixtures on the unmodified baseline checker. The actual operational
worklist/decoder/arena refinements and typechecking soundness remain open,
so this is a promising restricted mode, not a replacement release verifier.

The [fifth milestone](refinement-m5/README.md) formalizes independent
first-order monomorphic nondependent typing, mechanically recognizes actual
source application/lookup paths, and proves soundness for a concrete
executable normal-fragment model. Its closed theorem assumes a well-formed
signature, not an oracle for typing or conversion. The actual Rust runtime
refinement, dependent typing, inductive/recursor and full Peanis coverage
remain unproved; an accepted diagnostic identity example is not an actual
full Peanis certificate. Stock Lean remains the sole release verifier.
