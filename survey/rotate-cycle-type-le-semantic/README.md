# cycleType_finRotate_of_le: verified PA-backed semantic interpretation

**Semantic-equivalence-only. This is not an exact port and contributes zero to exact coverage.**

The original pinned Mathlib theorem remains quantified over every natural carrier size; the original hypothesis of size at least 2 is retained, rather than choosing a fixed modulus. The complete raw type was independently obtained from the actual theorem declaration by stock Lean, and the entire equivalence type was accepted by a fresh kernel definitional type check and typed-let assignment.

The raw singleton cycle-type equality is equivalent to the full concrete signed orbit predicate and every point moving. The reverse direction uses the general IsCycle.cycleType theorem, the characterization of full-support cardinality, and the actual finite carrier cardinality; the forward direction uses general card_cycleType_eq_one and sum_cycleType. No original Fin rotation theorem is used as a proof in either direction.

The coded target uses the complete kernel-definitionally identical native rotation record and its index mapping. In the PA language, the rotation graph on indices 0..i has an increment branch below i, wraps i to 0, and fixes values above i. The checked nofixed-inside formula says that for every positive i and j<=i, every graph output is different from j. For the cycle-type case the same actual PA certificate additionally contains the general beta-coded finite orbit trace endpoint induction and beta_append. The native interpretation derives a signed integer witness for every nonfixed point (a nonnegative offset embedded in Int); it does not replace the original signed witness type with a restricted source theorem. The closed coded result uses actual Replay.exportedNegative and has no Lean axioms.

The host semantic equivalence (both directions) discloses propext, Classical.choice and Quot.sound. The raw type's axiom dependency array is recorded separately. Each fresh source audit traverses opaque proof values and types and excludes all eight related original source constants, including the four raw targets and the previously independently PA-proved IsCycle originals. Source names are not credited as exact. Existing stock Lean 4.33.1 and Mathlib pin 0df444a360eaa60ab8c11dca51a86af692955474 are required.

Reproduce using check-stock.ps1 with the pinned Mathlib workspace. All local native support source and PA artifact bytes are included, with SHA-256 recorded.
