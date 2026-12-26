# PA finite sum-of-squares witness for all natural numbers

The complete first-order PA graph is the finite prefix accumulator summing one square at each step. Actual PA beta trace totality and induction prove that for every length n the endpoint is n, for every valid trace. The native computational list-like accumulator `squares` adds 1*1 to the previous value, and its value equality to n is recovered from both independently checked PA totality and PA endpoint correctness; the native inductive IsSumSq constructors only interpret that arithmetic witness. The original whole native `Nat.isSumSq` has fresh stock typed assignment and opaque-transitive original proof exclusion, raw [propext], saved zero.

Official stock Lean 4.33.1, pinned Peanis and Mathlib. Reproduce by copying generator/squares.mjs to .work/nat-sumsq172 and using the pinned producer; compile standalone Replay and native Host with published prior GraphBridge/RatValReplay.
