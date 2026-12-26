# Complete prime-divisor enumerations and generic finite folds

Four original named Mathlib source theorem types are certified, with their complete arbitrary carrier, universes, function f, and supplied CommMonoid or AddCommMonoid instance retained:

- Nat.Prime.prod_properDivisors
- Nat.Prime.prod_divisors
- Nat.Prime.sum_properDivisors
- Nat.Prime.sum_divisors

These are not specializations to Nat-valued folds, nor a claim that arbitrary monoids themselves are arithmetized.  The relevant complete finite arithmetic enumeration is independently certified by unconditional PA: for every prime p and d, membership in the proper divisor range is exactly d=1, and membership in the full divisor range exactly d=1 or d=p.  The same PA bundle certifies 1<p.  The host constructs the actual clean scalar representatives of the original Mathlib divisor Finsets as sorted increasing filtered Nat lists, proves their complete native list equality to [1] and [1,p], and transports each generic finite fold using only the supplied monoid laws and definitional list computation.  There is no arbitrary selected carrier or function, and no imported original theorem proof.

For all four exact declarations the official Lean 4.33.1 kernel compares the full pinned original type at its actual universe parameters, checks a raw typed let, and audits proof values including opaque dependencies.  Original raw type axiom metadata is [propext, Quot.sound, Classical.choice], while every normalized saved theorem is zero-axiom.  The opaque-inclusive check requires actual Replay.exportedNegative reachability and rejects dependence on the original source theorem.

The preserved official stock PA verification is self-contained and saved in evidence/prime-divisor-fold.  check-stock.ps1 independently recompiles the source support and PA replay with a fresh stock build and then runs each original source gate.  Set LEAN_PATH to the pinned Mathlib package and dependencies before invocation.  No slean is involved.
