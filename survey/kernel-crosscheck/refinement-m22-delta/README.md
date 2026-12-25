# M22: lazy delta orchestration, finite native arithmetic authority, and source limb addition

Pinned shipped slean v4.33.1-slean.1.16.0 commit a4a914958b8daf0f66f02625f6a7455b61d6ac00.
Official Lean 4.33.1 build 819816b2e0a3bf405af45ae5c7af2491d8f5bee6.
No production trust changed. This is not a complete actual Rust kernel or executable verification.

LazyDelta: exact typed source unfolding of applied head through all
dependent arguments; arbitrary finite left/right/both delta/WHNF steps
preserve original equality, composition with terminal comparison, source
same-constant argument shortcut and dependent projection wrapper
congruence. Reduction step and recursive equality soundness contracts
explicit; projection mapping actual stock M19/M21 examples.

NativeRules: 17 exact closed stock rfl equations for Nat.add, Nat.mul,
Nat.sub via pred, Nat.pow, Nat.beq, Nat.ble. All zero axioms.
NativeSound: proves universal literal semantics of these six operations
and helper pred by induction from authenticated recursive equations.
Word/limb runtime arithmetic still must match these exact Nat operations.
RuleInstantiation: typed beta/application specialization for exact closed
one/two-binder rules (audited ordered environment and substitution).
ClosedAuthority: exact finite VDefEq table, derives all 17 closed rule
judgments from its admissible authenticated environment membership, and
derives all infinite typed literal instances from finite rules and exact
constant signatures. ActualNativeBinding: reifies all finite table
expressions, independently stock Kernel.check and Kernel.isDefEq of exact
types/lhs/rhs against the actual stock rfl declarations and verifies
lhs=rhs; 17/17 axiom-free. This is an authenticated stock proof object
binding, not arbitrary external Eq theorem or shape-only authority.
Need integrate these additional exact rule roots into actual fixed gate
before claiming runtime authority. Source Builtins::of only checks type
shapes, not definition values; restricted proof requires full exact
stock-authenticated matched declarations and correctly authorized rules.

WordArithmetic: verified UInt64 checked add/mul success, saturating sub,
div/rem explicit zero case, bitwise and/or/xor readback, half bounds,
carry primitive low word and carry bit mathematical semantics. No claim
Rust std intrinsics/compiler or long-limb arithmetic automatically verified.
LimbSource: exact source word-list long addition, paired carrying_add
and high-only overflowing_add, carry remains 0/1, exact map/readback with
UInt64; swap operands so longer left, append final 1 if carry, preserves
arbitrary-length semantic sum; trailing-zero normalization preserves
value. Reviewed source model; actual Rust memory/primitive/evaluator
mapping remains required. Long subtraction/multiplication/division,
gcd, bit operations/power in long path not discharged. Native execution
via reduce_native eval_native is excluded from this restricted no-loader
PA route. Other arithmetic branches must reject or independently verify.

source_tie.rs recognizes ordered exact source fragments of 22 pinned
routines in conv.rs/whnf.rs/rules.rs/builtins.rs/number.rs/mag.rs.
Tagged exact git comparison independently clean. It is a narrow reviewed
source-model tie, not a verified compiler/operational semantics.
Reproduce rustc --edition 2021 source_tie.rs on the tagged checkout.
Under official Lean compile LazyDelta, NativeRules, NativeSound,
RuleInstantiation, ClosedAuthority, ActualNativeBinding, WordArithmetic,
LimbSource. Prerequisites: M20 ConversionSource, M21 LevelContracts,
M7 CompactNat/LevelBridge, pinned Lean4Lean Typing.Lemmas and upstream
kernel-levels audited proofs, M11 stable stock Replay.lean. No candidate
proof declarations in stable prelude. All metatheorems standard-only,
actual stock bindings zero axioms; source/logs only.