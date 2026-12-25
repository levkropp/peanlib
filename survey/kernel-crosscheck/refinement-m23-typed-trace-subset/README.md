# M23: independent typed conversion trace validator, actual source argument subset

Pinned slean 1.16.0 upstream commit a4a914958b8daf0f66f02625f6a7455b61d6ac00,
official Lean 4.33.1 build 819816b2e0a3bf405af45ae5c7af2491d8f5bee6.
No production trust changed. No complete native acceptance theorem.

TraceChecker.lean validates explicit compact typed equality DAG rows
(context, lhs, rhs, type). Rules (13): independently inferred leaf,
authenticated checked authority, symm/trans, dependent application,
type cast, lam/Pi left and actual right context, beta, eta, proof
irrelevance. Every child takes a prior checked row only; application
requires exact expected argument domain, types and contexts, and
substitutes the left argument in the result. Unknown rule or malformed
claim rejects. No untyped success or admitted uniqueness used. Exact
row sequence and expected final conclusion theorem, standard metatheory.

TraceTests.lean proves accepted beta and seven rejections via ordinary
decide: swapped references, forward reference, wrong context, wrong
type, unavailable authority, false claim, loose bvar.

CheckedSig.lean constructs an actually Ordered abstract VEnv by
fresh-declaration signature insertion, each type independently checked.
This gives no authority to arbitrary candidate definitions; actual
stock-matched signature identity is checked separately.

Actual source input from website M23:
fresh.trace SHA256 90ca844c06b42c8ff45e7c255c7620c40dc6927c3cb3d0e2aa7a6a18970a4b4c
FreshCandidate.ndjson 20efa7dcabce8b59d28542114e8c54bd0874aa414cf2741b14c2d2dcc861def3.
select_trace.py verifies structured runtime N name chains against
candidate NDJSON name rows, exact U empty universe lists, raw V node,
spine length, matching successful empty-context A B/D/P frame, same
actual/expected V and supported closed Nat, literal/constructor/app
only, tree size <=128, depth <=64. RawCases.json exact selection
criteria and all eligible event IDs; RawCases.lean compact prior-only
shared raw DAG and representative unique pairs. No caller-derived name
strings or presumed raw ID equality. Website owns actual source emitter
and its source tie; parsing script is explicit-reviewed adapter, not
formally verified decoder.

ActualSubset.lean independently stock Kernel.check and Kernel.isDefEq
exact 22 model signature types vs actual stock baseline, all no axioms.
Build actual Ordered signature; decode 3416 raw value nodes through
typed checked leaves and exact dependent app, 6262 rule steps, all
3404 unique raw argument/expected-type pairs accepted, representing
16549/30574 argument events. checkCase_exact proves accepted raw
case tracks exact expression/type IDs, empty context and independently
typed argument. Entire subset checked by #eval (compiled Lean with
proof-producing metatheory; not every case stock proof), actual first
64 raw DAG nodes/89 steps/16 unique cases checked by ordinary stock
decide theorem. No final theorem or nontrivial conversion E/C claim;
other source path events remain unverified.

Reproduce: use the exact M23 website fresh.trace and M22
FreshCandidate.ndjson, run select_trace.py trace candidate RawCases.lean;
compare JSON counts and hashes. Compile TraceChecker, TraceTests,
CheckedSig, RawCases, ActualSubset under official Lean 4.33.1, prior
M7 CompactNat, M21 BinderSource, M10 stock stable proof modules and
pinned Lean4Lean Typing.Lemmas. ActualSubset only imports fixed stable
Replay module (no candidate declarations). No admitted uniqueness,
only standard axiom dependency lists. This packet contains source/logs
only and omits full raw trace (website packet provides it).