# M6 research: source-linked sequential NDJSON binding

**Experimental restricted decoder and proof packet, not whole-kernel soundness
and not a production change.** Baseline Rust slean tag
`v4.33.1-slean.1.16.0`, exact commit
`a4a914958b8daf0f66f02625f6a7455b61d6ac00`. No upstream PR, no changes to
the actual Peanis/Peanlib checkout or checker, no release acceleration.

## Actual code
`restricted.rs` is a safe sequential canonical NDJSON path through the real
slean_term Store/Builder/Frozen implementation. It bypasses the concurrent
bulk reader, fast parser and sparse renumbering. Its guard accepts only a
dense canonical stock lean4export 3.1.0 stream, exact stock Lean 4.33.1 hash,
same full expected byte array, and explicit structured theorem name. Each
line is parsed and canonically re-encoded; the independent typed event gate
rejects undefined, forward, duplicate or out-of-order IDs before construction.
Each table checks an injective serialized-to-internal ID mapping; all lookups
and declaration counts are checked conversions, not lossy casts. All original
declarations are transported and inversely round-tripped including kinds,
flags, universe parameters, mutual membership, inductive/constructor/recursor
metadata and rule RHSs.

After freezing, the actual store validator runs, exact live name/level/expression
sets and inverse maps are checked, and every row's exact payload/view, level
list, big numeral, binder info, flags and loose bound variable range are checked.
Then a *second independent encoding* inspects the actual Frozen names/levels/
expressions and actual declarations, reconstructs canonical records using the
inverse maps, and compares every byte to the original authenticated line.
The structured target is looked up in the validated serialized name chain,
not a potentially ambiguous dotted rendering. No additional source proof
claim is derived just from a matching hash or printed type.

`policy_binding_research.rs` connects this decoder to the M4 restricted
whole-export dependency policy and actual `nbe::check_export_nbe` with fixed
full-check options (one thread, no only/read-only, no external theorem source).
It additionally checks every serialized expression row, including unused rows,
for object-language closed-world constant naming and forbidden shapes.
Any failure rejects, with no unverified fallback acceptance.

## Machine-checked formal results
`source_tie.rs` pins 15 exact Rust blobs in the tagged checkout, recognizes
the actual Counts reference/publication code, Table append/inverse, checked-
length exact row zip, record reference arms, exact frozen reencoding and
integrated full-policy caller, and generates the precise imported
OrderModel.lean and BindingModel.lean. SourceTie.log retains proof model byte
hashes. This is a narrow trusted source-to-model mapping, not a universal Rust
MIR semantics verifier.

Stock Lean 4.33.1 checked all the supplied proof modules (StockProof.log):
- OrderProof: for every accepted finite event stream every typed reference
  is defined by a prior event or genesis, each publication is fresh, counts
  exactly characterize defined serialized IDs.
- BindingProof: injective table append/lookup; exact live-set and row readback;
  exact typed transport, arbitrary-depth dependency reachability reflection
  and full declaration inverse-roundtrip identity.
- CodecSchema: structural token encode/decode injectivity; byte-by-byte
  reencoding identifies exact intended typed record *under explicit
  lexical rendering injectivity*. Field/list boundaries and payload are
  part of the model; this still does not prove JSON escapes/UTF-8 semantics.
- PolicyModel/PolicyProof: unchanged M4 worklist formal proof.
- ClosureTransfer: compose M4 accepted actual traversal and exact bound source
  graph, transporting every reachable source declaration dependency to an
  allowed declared real constant, with injectivity needed only for allocated
  names. Binder names aren't conflated with constant dependencies.

Every printed theorem depends on standard Lean axioms only
(propext, Quot.sound, and where necessary Classical.choice); no sorry or
nonstandard assumptions encoded as axioms.

## Real independent stock-exported PA fixtures
Stock Lean version 4.33.1, commit
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. Clean pinned Peanis commit
`eeb77c79c5cb80abfa709301af9cc02f0c346081`. Official public
leanprover/lean4export tag v4.33.0 commit
`15f6055e299ad5b89345e533cc2192f4cc00f659`, built with the **official stock**
Lean 4.33.1 override (not the slean exporter). StockAudit.lean/log record
the exact theorem type and zero-axiom audit. The captured exporter bytes
are unmodified. ActualStockExports.log records independent decoder and
full actual kernel policy acceptance, exit 0, for all three:

| source theorem | raw bytes | NDJSON lines | declarations |
| --- | ---: | ---: | ---: |
| Examples.zero_add | 734299 | 13306 | 252 |
| Examples.zero_add_nat | 1207200 | 22220 | 332 |
| Peanis.Mertens.closed | 288868 | 5218 | 156 |

SHA256s are in ActualStockExports.log; these are ordinary user-source proof
fixtures, not synthetic equivalents. Mertens.closed certifies syntax
closure only, not Mertens or RH itself. RustTest.log additionally records
both actual tagged kernel diagnostic tests passing (correct fixture,
malformed/ambiguous rows, wrong pins/bytes, absent/non-unique target,
duplicate aliases, forward refs, forbidden axiom, structured separator).
No claim about arbitrary full Peanis export acceptance is made.

## Reproduce
1. Apply RustCode.patch in an isolated checkout of the exact Rust tag.
2. Compile source_tie.rs with rustc --edition 2024, invoke with checkout root
   and a private output directory. Its generated OrderModel.lean and
   BindingModel.lean must match the packet exactly. Use official Lean 4.33.1
   to compile the model modules, then OrderProof, BindingProof, CodecSchema,
   PolicyModel, PolicyProof and ClosureTransfer with the compiled proof
   directory on LEAN_PATH. The packet contains no trusted compiled object.
3. Run cargo test --locked -p slean-kernel --lib policy_binding_research
   -- --nocapture. Local rustc 1.93 requires RUSTC_BOOTSTRAP=1 and
   RUSTFLAGS=-Zcrate-attr=feature(atomic_try_update) for the exact tagged
   source; not a verified compiler choice.
4. Build the exact exporter with lake +leanprover/lean4:v4.33.1 build.
   From the clean pinned Peanis checkout, use lake env path/to/lean4export
   Examples -- Examples.zero_add, similarly Examples.zero_add_nat, and
   Peanis.Mertens -- Peanis.Mertens.closed. Capture stdout as bytes; independent
   stock Lean must check StockAudit.lean with the pinned Peanis library paths.
5. Build cargo build --locked -p slean-kernel --example binding_probe;
   call binding_probe <candidate path> <authenticated expected path>
   Examples zero_add (separate structured name components), etc.

## Explicit residual trust boundary
The formal statements quantify every accepted finite model event stream and
arbitrary graph reachability. The real source is tied by exact pins and
narrow recognizer; the validator independently checks the actual data rather
than assuming the optimizing decoder is faithful. Remaining assumptions:
canonical JSON byte escaping/UTF-8 lexer/rendering injectivity and correspondence
to the verified token schema, parser/writer semantic correctness at that
boundary, exact store memory/accessors/allocator and thread-safe Rust std
collections, complete expression/cached metadata semantics beyond the tested
readback flags, Rust compiler/binary faithfulness, authenticated stock
exporter output + structured theorem and pinned toolchain identity, and actual
kernel inference/conversion/inductive soundness (M5 separate research).
A successful restricted policy is not a proof of all Rust/kernel functions.
Unsupported canonical forms (nonempty metadata, strings, sparse/duplicate
record assignments, unused forbidden references, other toolchain) reject;
they must use independently trustworthy stock Lean, never be accepted
through a weaker fast path.

