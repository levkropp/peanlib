# Finite multiplicity of natural and signed integer divisors in PA

Four exact original Mathlib theorems:

* Nat.finiteMultiplicity_iff
* Int.finiteMultiplicity_iff
* Int.finiteMultiplicity_iff_finiteMultiplicity_natAbs
* padicValRat.finite_int_prime_iff

The PA arithmetic formulation of finite multiplicity of a in b is existence of a natural index n and a value x satisfying the actual beta-coded exponentiation graph for a^(n+1), with x not dividing b. The canonical PA theorem proves the full iff with a≠1 and b>0, including a=0, a=1, b=0. It also proves the stronger explicit witness exponent n=b: whenever a≠1 and b>0, the value a^(b+1) does not divide b. This uses the zero-base case and the genuine PA strict exponential growth argument for a>1. The exact native reverse proof supplies that concrete witness, rather than trying to extract an ordinary existence from a negative translation by using choice or the source's decidability theorem.

The signed integer interpretation uses the actual native Int.pow sign-magnitude branches and explicit integer quotient witnesses, including both signs of each argument and the zero case. It then identifies original signed finite-multiplicity with the same complete natural arithmetic classification. Prime positivity allows the final p-adic theorem's exact reduction to nonzero dividend. All four original propositions include their full original binders. No noncomputable emultiplicity/multiplicity definition is silently replaced.

The canonical checked PA receipt was independently replayed by stock Lean 4.33.1. The saved native proofs have no axioms. Original type dependency propext is disclosed separately. The four fresh stock source audit files compare each actual pinned original Mathlib type, require unmodified raw typed-let kernel acceptance, exclude the original source theorem transitively including opaque proof values, and require actual PA theory proof lineage. Existing zero-axiom native natural power graph and rational/integer sign arithmetic from rat-padic-norm-basic-exact are reused and hash-bound in the ledger.

To reproduce the canonical PA receipt, place generator/finite.mjs in .work/finite-multiplicity160 in a Peanlib checkout and invoke with stock checker PEANIS_FAST_ROOT_V3 at the recorded pin. For the native bridge, rebuild the prior rat-padic-norm-basic-exact NormBase and its dependency modules under their pinned Mathlib workspace, compile FMultReplay.lean and FiniteMultExact.lean, then run the four Fresh_*.lean source audits in separate stock invocations. FMultReplay is the canonical Replay source with only deterministic namespace isolation. Every delivered artifact is source or an actual audit log, not a compiled object file.
