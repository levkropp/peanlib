# M9 – proof-carrying dependent delta/beta, real receipt definitions
Stock official Lean 4.33.1 (819816b2); Lean4Lean 61ff34dd + batteries
4488d40d. Imports the M7 packet's Dependent.lean / CompactNat.lean.
Conversion.lean executable functions return actual independent typed
Lean4Lean equality/typing proofs; no Theory.Inductive imports/sorry.
Universe sort conversion accepts semantic equivalence rather than syntactic max/imax.

SequentialReplay.lean starts with stock-known, *not yet authenticated in the
model*, non-Replay signature/definition data. Excludes all names belonging to
Replay, then checks each candidate before adding its exact definitions/equations.
Real rat_add_den_gcd Replay from M7 export (stock source SHA E8BEF4DF...):
11 definitions freshly admitted, no unchecked Replay equations or theorems.
Current diagnostics are ~620ms total, not comparable production timings and
NOT evidence Replay.verified/exportedNegative were independently accepted.
Both theorem proofs fail at decide computation after successful DependentEq Bool
forcing; see ForcePiTrace.log. Need recursors/iota, projections, compact
Nat reductions and actual decoder-bound authenticated baseline authority.