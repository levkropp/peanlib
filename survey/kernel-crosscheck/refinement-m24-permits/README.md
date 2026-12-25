# M24: actual nontrivial PA permits conversion evidence

Pinned official Lean 4.33.1 build 819816b2e0a3bf405af45ae5c7af2491d8f5bee6
and actual slean 1.16.0 source telemetry from M23. No production changes.
This proves a specifically selected real conversion family, not the
entire Rust kernel, source-to-binary semantics, or final target acceptance.

PermitsModel and PermitsAuthority:
exact Nat/Term/Form constructor syntax, universal typed term/form
judgments, substitution/lift readback, generic closed equation
specialization; finite nine-rule table using existing M11 stock verified
CheckerRules.firstBot/Eq/Mem/Imp/AllN/AllS, permitsPA and StockRules
boolAndFalse/True. PermitsBinding independently reifies actual model
types/lhs/rhs and stock kernel-checks exact comparison; 24 actual
signature declarations and 9 actual finite rfl rules, all zero axioms.
These are fixed already authorized stock rule roots, not arbitrary
candidate equations.

PermitsSound proves universal firstOrder and Theory.permits PA
definitional equality by structural induction, including dependent
typed application congruence for Bool.and and precise constructor
cases. PermitsEnv builds actual ordered abstract environment from
finite stock signatures and checked equation endpoints, then proves
the exact finite authority and universal actualPermits theorem. All
metatheory only standard axioms, no sorry or admitted uniqueness.
PermitsReadback is executable proof-carrying parser from raw compact
terms/form constructors to exact VExpr interpretation, verifies left/right
Bool.true versus PA permits argument and firstOrder truth, rejects all
other expressions or non-PA theories.

Actual trace identity:
fresh.trace SHA256 90ca844c06b42c8ff45e7c255c7620c40dc6927c3cb3d0e2aa7a6a18970a4b4c.
FreshCandidate.ndjson SHA256 20efa7dcabce8b59d28542114e8c54bd0874aa414cf2741b14c2d2dcc861def3.
select_permits.py independently checks actual runtime structured N names
against exact candidate wire name chains, exact source U empty universe
lists, raw V node/spine/child refs, matching successful empty-context
E/C frame. Selects arbitrary monomorphic closed exact PA permit
comparisons against Bool.true, with bounded tree size<=4096/depth<=64.
PermitRaw.json gives exact IDs/counts, PermitRaw.lean shared prior-only
data. 1912 source accepted E/C frames, 956 unique non-identical pairs,
4174 raw shared value nodes. ActualPermits reconstructs exact
pair IDs and proof-checked equality at Bool; all 956 accepted in runtime
evaluation of verified checker, first genuine 128 raw values / 32 cases
proved by ordinary stock decide. checkCase_exact proves exact source
pair/typed equality correspondence. Other conversion paths remain unverified.
PermitsTests ordinary decide 3 positive / 7 rejection cases (wrong PA
theory, false firstOrder via mem/allS, false left, malformed formula,
wrong raw ID, future/out-of-range ID).

Reproduce: exact M23 website fresh.trace and M22 FreshCandidate.ndjson;
run select_permits.py trace candidate PermitRaw.lean. Compile
PermitsModel, PermitsAuthority, PermitsSound, PermitsBinding, PermitsEnv,
PermitsReadback, PermitRaw, ActualPermits, PermitsTests with official
Lean and prior M23 TraceChecker/CheckedSig, M22 ClosedAuthority,
M10 authenticated RulesStock/PeanisRules, stable Replay.lean, pinned
Lean4Lean Typing.Lemmas. Source-only packet; full trace in website
packet. Actual parser is a verified model, external trace extraction
and actual Rust emitter correspondence remain explicit trust boundaries.
Additional whole-array ordinary decide attempt at 800,000 heartbeats deterministically timed out during whnf. No full-array stock theorem was produced; only 32-case stock prefix and whole verified-model execution are claimed in this packet.
