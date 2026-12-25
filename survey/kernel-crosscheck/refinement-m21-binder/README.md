# M21: right-domain binder scope, fresh Expansion readback and typed levels

Pinned shipped slean 1.16.0 commit a4a914958b8daf0f66f02625f6a7455b61d6ac00.
Official Lean 4.33.1 build 819816b2e0a3bf405af45ae5c7af2491d8f5bee6.
No production changes. No complete Rust source/executable soundness claim.

BinderSource: actual def_eq_binding_open opens a local of the RIGHT
domain ds, while the declarative lam/Pi rule uses LEFT domain dt. Audited
context conversion from Lean4Lean Typing.Lemmas yields exact typed
lamRight/piRight and arbitrary finite comparison telescope Walk.sound.
Unread sentinel substitution conditional on both read sets, exact reverse
stack cleanup. The terminal recursive equality remains contract.

LocalSource: exact source Locals.add/open/close model proves numeric
freshness, old readback, new readback, unchanged all after close, and no
reuse even after a local closes. Bound newest-key substitution, older
key disjointness under actual values-name-older invariant. Actual arena
publication, FVar node decoding and full replacement remain premises.

FreshReadback: explicit named binder syntax with arbitrary nested
dependent Pi/lambda, universal globally fresh renaming preserves exact
de Bruijn readback; insertion into context equals liftN at any cutoff;
source-shaped Expansion reads back to exact eta term and composes
with M20 typed eta theorem. Actual Rust readback relation and fresh V
publication still must be established.

LevelContracts: pinned upstream kernel-levels model's semantic theorem
is composed with Lean4Lean VLevel and typed sort/constant rules. Rank
variant explicitly avoids equating declaration parameter order with the
actual source Name ordering: any source rank with left inverse gives
exact valuation transport. Need demonstrate actual raw Name comparator
rank and runtime ID/normalizer correspondence, cache soundness. Existing
upstream source proof ties are reviewed model links, not universal
verified Rust operational semantics. No admitted uniqueness or induction.

ActualPProd: independently checked exact primitive raw projections for
PProd.fst/snd, both zero axioms (actual operational dominant structure).
Separate M19 existing projection cases untouched. Website actual trace
37,052 probes, 32,491 successful, none String, 34,910 PProd. Trace is
separate operational evidence not proof.

source_tie.rs recognizes 19 exact pinned functions in conv.rs, locals.rs,
mod.rs, bind.rs, level.rs, including actual right local, unread, replace,
open/close, level comparator/pairs. Compare snapshots against pinned
source. Extraction is reviewed narrow linkage, not a verified compiler.

Reproduce rustc --edition 2021 source_tie.rs and run tagged checkout
argument in working directory. Official Lean builds BinderSource,
LocalSource, FreshReadback, LevelContracts, ActualPProd in order. Requires
prior reviewed M19 ProjectionSource, M15 ClosureSupport, M20
ConversionSource, M7 LevelBridge and exact pinned upstream kernel-levels
compiled proof module. ActualPProd requires only stable stock Replay
prelude (M11). All metatheorems standard-only axiom lists, both raw
projection rules no axioms. No production trust changed.