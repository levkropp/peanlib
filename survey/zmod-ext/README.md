# ZMod modular arithmetic extension

The full pinned Mathlib ZMod definition has an integer branch at modulus zero and finite residue branch for every successor modulus. This independently checked tranche extends the first ZMod audit to subtraction, negation, carry, strict range and cross-modulus casting. The integer branch is retained in ZModExtBridge.lean; the finite branches use the exact natural subtraction and remainder operations defining Mathlib's Fin implementation. Every positive-modulus assumption is inherited from the actual source or a strict bound in that source.

The certificates are independently generated and replayed against the pinned PA checker. Exact comparison and fresh import verify source type definitional equality and empty axiom dependencies for each alias. The bridge imports the previously audited survey/zmod/ZModBridge.lean, which in turn imports survey/pnat-gcd/GraphHost.lean. The pinned Mathlib matcher is used to preserve definitional equality for the full cross-modulus cast rather than replacing the integer branch with a finite-specialized function.

Reproduce in the repository root (using the pinned Lean and Mathlib environment):

    node survey/zmod-ext/generate.mjs
    python survey/zmod-ext/exact.py