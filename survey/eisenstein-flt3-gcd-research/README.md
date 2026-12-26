# Research-only Eisenstein gcd/Bézout theorem

Actual official stock V3 PA Euclidean and norm bundles, plus actual independent V3 conditional GCD bundle. All three share exactly the same canonical PA syntax and kernel; linked source is exact deterministic namespace replacement. Actual independent stock compilation of each module and formal PA two-step Derives.app, target binding, scoping and negative export. This is an unconditional PA proof of the normalized signed-coordinate Euclidean gcd/Bézout bundle. No exact Mathlib source credit, no claim of full FLT3. Use composed-certificate.json and component-index.json for strict provenance.

## Replaying the composition

From an isolated scratch directory, copy `euclid/Replay.lean` as `Replay.lean` alongside `EisensteinNormLinked.lean`, `EisensteinGcdLinked.lean`, and `EisensteinGcdFormal.lean`. Use official Lean 4.33.1, with only that scratch directory on `LEAN_PATH`. Compile `Replay.lean`, `EisensteinNormLinked.lean`, and `EisensteinGcdLinked.lean` in that order to local `.olean` files; then check `EisensteinGcdFormal.lean`. The recorded audit reports list the zero-axiom results, including the full unconditional `fullPA` and `exportedNegative`. The root repository’s `validateComposedCertificate` independently validates the component index, canonical replay hashes, ordered premises, formal declaration binding, and actual recorded audit reports. The checked composition uses two explicit `Derives.app` steps, not an assumption of either premise.

This foundation is retained for the subsequent exponent-three descent; the descent itself remains a separate proof obligation.
