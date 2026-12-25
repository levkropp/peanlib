# Addendum to CakeML/HOL4 checkpoint (no production change)
The exact same pinned official HOL4 now also proves persistent integer-map
constructor decode equivalence with the pure list model, including every
index insertion/lookup, synchronization of every data row, and exact target
and certificate selection. verify_fast_exact and verify_fast_sound preserve
the exact authorized target and PA/standard-Nat result. Four theorem tags
audited with only normal DISK_THM and no explicit axiom/cheat oracle tags.
This replaces only the data decoder table, not the direct recursive proof check.

Independent stock Lean TargetLiteral.lean is generated solely from the 168
authorized target-only data rows (no candidate input) and proves exactly
r167 = AuthorizedCarryTarget.authorizedFormula via rfl with zero axioms.
The generator was updated accordingly. This separate typed constructor
reconstruction avoids the earlier target decoder's incidental propext
dependency. HOL4 exact_authorized_rows already binds its own equivalent
decoded literal.

The re-run constructor-tie.json in this addendum refreshes whole-file
hashes after formal model proof-only edits. 31 exact clause matches remain.
No proof-producing CakeML translation receipt yet; official translator
dependencies are building. No claim native application implementation
guarantee or new PA proof / exact Mathlib source credit.
