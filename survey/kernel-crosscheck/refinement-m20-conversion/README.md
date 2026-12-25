# M20: actual source-linked conversion branch soundness components

Pinned shipped slean v4.33.1-slean.1.16.0 commit a4a914958b8daf0f66f02625f6a7455b61d6ac00.
Official Lean metatheory 4.33.1; no production changes or executable guarantee.

source_tie.rs locks ordered exact branch source for eight conv.rs routines:
proof_irrel, def_eq_args/app, eta, is_nat_zero, nat_pred/is_nat_offset/def_eq_offset.
The snapshots and local tagged git comparison identify the source; this is a
reviewed narrow source-model tie, not an automatic formal Rust semantics.

ConversionSource.lean uses only Lean4Lean Theory.Typing.Lemmas (not its
admitted UniqueTyping/Injectivity or Inductive modules).
- Rust equal-length reverse/forward zip success ⇔ pairwise equality.
- Arbitrary dependent application telescope congruence; exact result
  type substitutes left arguments. The caller must provide genuine typed
  left telescope and recursively sound equality at each argument's type.
  This is not generally discharged by the current Rust V comparison.
- Proof irrelevance from both typed terms and comparison of their Prop
  types at sort zero. Early not-proof shortcut never grants acceptance.
- Lambda eta from actual type and expansion readback, recursively sound
  comparison. Does not prove arena open/close/Expansion representation.

NatOffset.lean uses earlier CompactNat verified compact syntax. It proves
zero and predecessor readback for actual valid Nat literal and exact
Nat.succ applications; offset acceptance follows from recursive predecessor
comparison at builtin Nat and authenticated zero/succ signatures.
Actual NatBig canonicalization, small/big arithmetic and V-ID mapping remain
explicit premises. No runtime unary expansion. Not a guarantee for full
def_eq or source implementation. No reliance on upstream admitted proofs.

Reproduce: rustc --edition 2021 source_tie.rs then run with pinned checkout
from this directory. Compare conv.rs against tag; independently compile
ConversionSource.lean and NatOffset.lean with official Lean 4.33.1, prior
checked CompactNat and Lean4Lean Typing.Lemmas and all named dependencies.
Only standard metatheory axioms in logs; no sorry. General cyclic
defeq/eval/typing recursion, supported arena operations and actual binary
refinement remain open. No claims of new production proof trust.