# M40 — stock proof-carrying compact PA + exact native trace envelope

Source-only research packet, no production changes or source-credit changes,
no compiled .olean/.ilean/executable, no trust change to shipped slean.
Official Lean 4.33.1 commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6,
actual original Peanis pin eeb77c79c5cb80abfa709301af9cc02f0c346081.
The native side uses the same exact previously authenticated instrumented
slean v4.33.1-slean.1.16.0 M35/M37 research worker and stock export
fixtures, not unmodified shipped slean. This is a **new restricted
proof-carrying acceptance path**, never evidence native kernel acceptance
alone implies stock acceptance or that shipped slean is verified.

## General stock-checked theorems

- CompactPA.lean reconstructs a PA Proof from finitely many untrusted
  topological hints, exact local context/goal, PA-only proof constructors,
  checked local inference constraints and earlier key references.
  Persistent bit trie: no hash trust, actual unique path keys, no duplicate,
  forward/missing reference, wrong context/formula, non-PA rules/holes, or
  non-final root accepted. Exact proof publication and preservation proofs.
  **verify_sound: verified p rows root = some d -> accept .pa p d = true**,
  verify_derives, verify_holds, all 17 audited declarations no axioms.
  Source uses actual pinned Peanis (not a second reimplemented PA logic).
  CompactPAReplay is same checker source with only import changed to the
  independently stock checked standalone Replay support from M11, allowing
  actual earlier native trace modules to coexist (same Peanis definitions).
  It also audits all 17 declarations with zero axioms.
- FastNativeEnvelope.lean abstracts the exact M37 ClosedEnvelope reference
  checker by preceding-frame lookup, proves dense index readback and
  publication correspondence for all frames. FrameTrie.lean gives a
  persistent bit-path alternative with a raw ID comparison and rejection
  of any occupied path before publication; **no injectivity assumption**.
  For every accepted trace, run_sound entails sequential M37 RefOK and
  exact final lookup agreement. M37 earlier child-parent and successful memo
  obligations therefore apply to every accepted frame, including no failed
  probe as success. This is structural trace validation, not native typing
  semantics.
- ExactRaw.lean explicit exact comparator on supported source/runtime Expr
  structure, including universe levels, structured names, binder names and
  information, Lam/Pi/Let, projection, literal and application. Unsupported
  metadata/free local/metavariable rejected. expr_sound proves propositional
  structural equality; no reliance on Lean Expr operational BEq being
  LawfulBEq (it is not). BoundPA/TrieBoundPA bind the exact original source
  header and actual native value header to independent authorized PA
  Derives syntax, exact source/runtime raw proof value readbacks, target
  name and root metadata; scopes allowed only M37 subset. Their accepted
  theorem entails independent valid PA Proof and exact authorized source
  header of the accepted result. **No assertion original native proof
  expression is itself well typed solely from this gate**; the proof-carrying
  route checks an independent exact PA certificate of that same proposition.
- CompactTransport.lean exact tagged row decoder, strict arity, scalar
  type, structured names/levels, expected independently pinned raw wire
  and trace identity; canonical typed re-encoder. General name parts
  roundtrip and pin_sound proved with zero axioms. TransportGate.lean
  accepts only decoded+bound native trace shape and successful independently
  stock compact PA certification. acceptPacket_sound, acceptPacket_derives,
  acceptPacket_binding are checked for arbitrary decoder success, not a
  fixture-only result. Decoder lexical fidelity / actual source-to-wire
  adapter / native instrumentation / compiler still boundary; transport
  digest fields compared to independently trusted expected identities,
  not an implementation proof of SHA or Rust binary. Exact M37 source
  decoder and trace envelope proofs reused. Meta theorems use only stock
  standard propext, Classical.choice, Quot.sound as shown, no sorryAx.
  Distinct actual PA proof generated from CompactPA alone zero axioms.

## Genuine evidence

Two exact committed receipts from the pinned original Peanlib source:
product_no_zero_right and signed_cancel_offset. ReceiptManifest pins task,
proof, standalone source bytes/evidence; independently parse task-only
formula, actual original certificate constructor table preserved verbatim.
Compact plan rows 11 (4,269-byte generated Lean data) and 127
(128,139-byte generated data); **exactCertificate : verified authorized
formula rows root = some original receipt certificate := rfl** ordinary
stock kernel, no native_decide/bv_decide. The two identical original task
formulas, exact original Proof certificates, actualAccept/derives all zero
axioms. Both distinct stock proofs in the native runtime gate likewise
exact original certificate/formula; original declared native proof absent
before/after. Actual authenticated 372 / 5,534 native frames, including
second 266 failed probes no equality credit and 13 supported scope identity
events; source/runtime exact header/value readbacks and frame metadata all
accepted under one general restricted gate.

Compact runtime transport JSON 42,322 /455,587 bytes. Actual canonical
row re-encoding of every source/runtime/env/frame/target/context row
identical to the independently stock-compiled previous M37 data and
normalized adapter input. No giant Lean TraceData data compile in actual
runtime gate. Codec tests reject wrong expected wire identity, foreign
schema, malformed frame mode. Actual first runtime decode/envelope/
readback/binding/compact PA elapsed25/10/22/13/20ms; second50/70/847/59/145ms.
Direct accepted API tested in all six full paired runs below.
Runtime gate *observation* is not a proof term. Final exact PA certification
independently reduces in stock kernel, so a forged parser/gate verdict
cannot establish a false PA theorem through this path.

Negative tests: 12 ordinary kernel-reduced zero-axiom rejections of wrong
target/root/context/goal/rule, missing/forward/duplicate child, wrong
specification, second-order induction, non-final root; 2 positive exact
PA basic proofs. NativeNegative proves collision and duplicate publication
rejection (stock metatheory axioms only), actual authenticated first
wrong target name/formula/header/value, duplicate frame/hint rejected;
actual earlier second failed native probe as later memo rejected.
Rejected-experiments folder contains two deliberately unsuccessful bounded
ordinary kernel native envelope/full-gate reflection attempts: Array
envelope exceeded 1.5GB cap and full Expr native gate Decidable reduction
did not finish to a constructor (opaque Expr primitives). Those exactShape/
exactNativeGate declarations are **not proved**, never used or imported.
Native gate runs as checked stock metaprogram over typed data and uses
the universally sound compact PA certificate checker; the actual final
PA theorem itself remains ordinary stock kernel-checkable zero axioms.

## Fair aggregate comparison (not an accelerator)

Three alternating fresh-process paired trials per same genuine receipt;
same official stock direct producer/exact stock kernel candidate that
native exporter consumes, same authenticated raw/native trace bytes,
same exact source formula and Proof certificate, all four actual stock
zero-axiom audits. Common already-built trusted stock/source-model helpers
excluded from both. Full pipe includes stock direct generation/check,
stock exporter, instrumented native worker, adapter exact normalization
and compact transport generation, verified original receipt input/source
binding, independent task-only authorization and compact plan generators,
fresh three stock data compilation processes and final direct
TransportGate.acceptPacket API + exact kernel PA certification. No native
data source compilation in the new gate. All measured stage subprocess
wall summed; hash validation/receipt/source transformations measured as
named stages where used. Orchestration overhead outside timing small.

Medians:
- small stock direct 1.650s vs full compact native 9.806s (5.94x slower).
  Internal final actual transport gate86ms; final whole process2.100s.
- second stock direct1.820s vs full compact native12.999s (7.14x slower).
  Internal final actual transport gate1188ms; final whole process3.634s.

Earlier M37 independent all-frame Eq theorem witness pipeline historical
medians10.265s and37.033s; reduction in overhead especially second is useful
but historical not contemporaneous. Current compact native gate not a
stock performance improvement; stock proof initially needed for current
exact export harness. No production substitution.

## Reproduce

Use exact official stock Lean 4.33.1 and pinned clean Peanis build.
Prior M11 standalone Replay support, M7 Lean4Lean/Batteries checked
models, M15 closure support, M30 EnvArena, M37 ClosedSource/ClosedEdges/
ClosedTraceSource/ClosedEnvelope/ClosedTraceVerifierProved artifacts
from earlier source packets. Prior exact original M35/M37 source
instrumentation and Rust worker binaries must be built as previously
documented (not provided as compiled files). The source-only packet
includes original authenticated raw native exports/traces and receipt
proof inputs for fixture replay. No original native target theorem
module imported in independent gate.

Stock replay of core: compile CompactPA.lean with pinned Peanis LEAN_PATH,
then CompactNegative.lean; for native metadata modules set exact previous
source-model LEAN_PATH including standalone Replay (not simultaneous
actual Peanis definitions), compile CompactPAReplay, FastNativeEnvelope,
ExactRaw, BoundPA, FrameTrie, TrieBoundPA, CompactTransport, TransportGate
in that order. Reproduction scripts retain original private worktree
layout and generate fresh research artifacts (adjust paths on another
machine). genuine.py regenerates task-only formulas and exact certificate
hints with original pinned Peanis, native_genuine.py contains deliberate
bounded first kernel-probe experiment, native_second.py actual second
runtime gate excluding failed probes; runtime_transport.py compares
typed normalized codec and stock proof. benchmark_compact.py 3 runs
actual paired full path with direct TransportGate API. audit_m40.py
independently stock checks final universal proof files and native
negative tests in exact import environment. No trust switch.
