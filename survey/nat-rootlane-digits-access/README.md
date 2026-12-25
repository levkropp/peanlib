# Nat digit random-access exact source coverage

The independently replayed PA theorem proves that a genuinely finite arithmetic quotient sequence, encoded by beta entries, yields quotient by the radix power at each index, via induction and positive radix quotient composition. The final residue is unique. The same PA certificate proves the beta append law used to construct the finite code in the host bridge. The two exact stock Mathlib types are Nat.getD_digits and Nat.head!_digits (all supported bases, including zero in the latter).

The source list getter depends on propext through a generated sparse case-dispatch proof. The kernel-definitional normalized clone retains the original list brecOn, sparse recursor, and Nat.casesOn structure, but uses the earlier independently normalized natural bitwise computation within its discarded branch dispatch proof. Exact source conversion is fresh kernel checked, original source dependencies preserved, and all saved theorems have no axioms. The proof itself uses the replayed arithmetic trace law, not an alternative native proof of quotient composition.

Driver scratch paths expect .work/nat-digits-access21 at repository root; verify.mjs checks scope_digit_access and graph.mjs/exact.mjs take this same id. package.mjs freezes only passed exact comparisons.
