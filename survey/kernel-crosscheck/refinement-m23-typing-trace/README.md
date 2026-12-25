# M23 — source-linked typing / conversion trace (research only)
This packet supplements M22. It proves no new Peanis/Peanlib theorem and does
not authorize replacing stock Lean. The checked candidate is the same
previously fresh M22 source candidate (SHA256
20efa7dcabce8b59d28542114e8c54bd0874aa414cf2741b14c2d2dcc861def3).
Exact upstream base a4a914958b8daf0f66f02625f6a7455b61d6ac00,
tag v4.33.1-slean.1.16.0. Experimental code assumes cumulative M6–M22
source patches. Only the five changed NBE source files + example are included.
They are exact as-run files, not intended changes to shipped slean.

## Actual run
The native worker has an independent target-only exact stock baseline gate
(M22), all previous conservative source instrumentation, and additional in-process
frame validation before registration. The raw trace has SHA256
90ca844c06b42c8ff45e7c255c7620c40dc6927c3cb3d0e2aa7a6a18970a4b4c
(12,836,619 bytes). Native worker check 428.553 ms including capture/serialization,
setup191.963 ms, 155 exact fixed stock names, zero denied or native evaluation,
5,193,325 independent environment readbacks. Exact final declared type raw
ExprId3399, proof raw ExprId24876, expected native V125 and inferred native V125.
The raw type/proof identities are already independently stock-authorized and
checked after the original M22 first native acceptance.

136,822 frame pairs; successful 39,046 T, 41,320 E, 21,733 C, 30,574 A.
Every successful A has exact child T for argument/actual type and, if actual
and expected domains differ, exactly one successful E child comparing those
types. Every successful E has exact identity, previously recorded memo pair,
or exact matching C child with actual memo insertion. All 17,658 memo inserts
and 4,960 actual hits have matching trace evidence. Every successful C has
a recognized source terminal branch (12,419 application, 5,237 lazy delta,
3,855 further WHNF, 183 projection, 39 quick). This is a structural
classification, not independent proof of those reductions. Successful T
requires exact type node/cache return; 8,517 type keys inserted.
63,987 actual raw V nodes, 46,868 flat App spines, actual local-context IDs
with immutable local declaration type/let-value triples. Actual exact
structured names (UTF-8 hex or numeric part), universe tree rows and actual
constant universe list readback preserve source identity.

## Frame schema (LF ASCII)
B frame parent T/E/C/A lhs rhs ctx (parent0 means top-level; NONE4294967295)
D frame mode result (T result is V ID, E/C/A boolean 0/1, - error)
K frame exact-source-marker lhs rhs
P frame arg actualType expectedDomain
M/H frame equality-key pair inserted / hit
F rawTypeExpr rawProofExpr expectedValue inferredValue
V id Tag open binds a b c d (exact native Node fields)
S valueId comma-separated actual spine args
N id anon / str parent hexUtf8 / num parent decimal
L id zero / succ child / max left right / imax left right / param name
U valueId universe-level-ids or -
Context is - when empty, or comma-separated localV:typeV:letValueV.
All source row IDs are session-local; no cross-session reuse claimed.
Unrecognized successful conversion terminal marker or a final nonidentity
comparison is refused by this restricted research gate. Structural checks are
not acceptance authority for an untrusted trace.

## Stock proofs
TraceComposition.lean defines proof-carrying row judgments with a precise
explicit semantic relation supplied by an independently validated typed
readback checker. It proves identity, symmetric prior memo, exact prior
typing-cache and conversion-cast composition; it rejects absent and wrong
memo, wrong typing/cache and wrong comparison children. Six theorem audits
are only standard kernel axioms (one fully axiom-free). It does not smuggle
Rust success as proof of the semantic premise. The independent M23 typed
checker from the core lane must discharge those premises. No full native
checker soundness, old binary guarantee, or production reliability claim.

## Reproduce
Build the exact source as for M22 with Rust1.98.1, private verified_policy
rlib, release LTO off, and m23_trace_worker example. Set M23_TRACE to a private
file path, pass M22 FreshCandidate.ndjson. Inspect NativeTrace.log.
Decompress fresh.trace.gz with Python gzip; put it beside validate.py and
tamper.py. Run python validate.py and python tamper.py. The latter changes
an argument type, final root, frame parent, memo insertion pair, memo hit
pair; all must fail. Run official stock Lean4.33.1 TraceComposition.lean.
The actual trace can be adapted to closed monomorphic constructor/Nat
subgraphs using the N,L,U,V,S rows. General closed/open closure denotation,
lazy-delta, projection, binder scope, level conversion, exact native
execution semantics remain independent proof obligations.
