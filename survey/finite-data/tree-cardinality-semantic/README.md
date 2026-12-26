# Binary-tree cardinality, full arithmetic formulation

Source: `BinaryTree.treesOfNumNodesEq_card_eq_catalan` from the pinned Mathlib revision.

This is a semantic-only comparison, not an exact PA-native port. Its raw finite-set cardinality expression uses host quotient/extensionality infrastructure. The complete statement for every natural `n` is equivalent to `CatCardLaw`, a first-order PA statement about two beta-coded sequences whose initial cell is 1 and whose next cells are given by finite convolution over all complementary pairs. The original BinaryTree source theorem and the adjacent Dyck cardinality theorem are excluded transitively from the native proof.

The stand-alone PA replay is immutably shared in content with the earlier Dyck cardinality result (identical task/proof/replay bytes); no new arithmetic theorem credit is claimed. The new native bridge differs: `convGraphRead` and `convGraphWitness` transport any actual recurrence `f(0)=1`, `f(n+1)=sum_{i=0}^n f(i)f(n-i)` into and out of the complete arithmetic graph. The tree recurrence is independently derived from the native disjoint union of ordered pairs of child trees; the Catalan recurrence is independently the established native recurrence. Neither assumes tree cardinality equals Catalan. `rawToCoded` and `codedToRaw` are actual bidirectional transports for the entire source, and the converse invokes the PA certificate's table existence.

`FreshSemantic.lean` checks the full raw source type, the typed equivalence, opaque-inclusive source-proof exclusion, all host dependencies, both directions, and the zero-axiom coded arithmetic theorem. Reproduce on stock Lean with `./verify-stock.ps1 -MathlibWorkspace <pinned-workspace>`.
