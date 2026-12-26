# Arbitrary-exponent Fermat over rationals, exact native port

The canonical full PA theorem is the equivalence between nonzero natural Fermat solutions and absence of nonzero signed rational solutions. Its rational graph uses arbitrary signed numerators and nonzero natural denominators, with cross-multiplication and power traces. Both implication directions, including exponent zero, are proved by the actual stock V3 certificate, not by a native theorem.

* Canonical task: 45e436ada349a8c2e6badf05186375226c9cd9549c7b5aad209040cceb4b9158.
* Canonical proof: 93b0ab2210b4021093252817fc8d9116d7709e23ab84d65b21c1bc2c293a524c.
* Canonical replay: afe7c7d62fbbad8b4e58ae422984ebd9a2977f3bc0ff3755def1378d90ad868e.
* Official stock combined V3 replay: 60.673 seconds, six audited zero-axiom declarations.
* Original source: fermatLastTheoremFor_iff_rat. Its raw type depends on propext, Classical.choice and Quot.sound; normalized complete source is kernel definitionally equal and saved theorem has zero axioms. Fresh exact source excludes the original theorem transitively and reaches the PA export (1737 visited).
* Prior PA support: v9 rational power and v8 arbitrary signed rational addition. Their canonical bytes and deterministic namespaces are recorded in evidence/prior-cert-isolation.json. Existing normalized Rat operations satisfy kernel definitional equality to raw operations: no replacement of the original proposition by an unverified specialization.

The clean native proof supplies reverse cross equality, fraction representation, nonzero characterization, arbitrary denominator addition, rational power, and both directions of the PA witness graph. Rebuild the 20 earlier source modules from survey/nnrat-complete-v9 and four local replay modules in the order of evidence/build-order.txt, using the Mathlib pinned LEAN_PATH, historical stock Peanis modules as needed, and an isolated directory. Then build RatFLTCleanSupport, RatFLTCleanExact and execute RatFLTCleanFresh in fresh stock Lean; the saved audit logs report all zero native support axioms and the full raw original type gate. The immutable canonical V3 receipt remains independently replayable. This exact port supersedes the earlier semantic-only record; it is one source slot, not two.
