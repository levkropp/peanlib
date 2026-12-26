# Primorial prime-factor set equality: semantic only

The complete pinned original theorem `primeFactors_primorial` asserts equality of two native Mathlib finite sets. The actual Finset/Multiset quotient carrier retains source-type dependencies; this is not a kernel-definitional equality with a clean natural-number formula. No exact coverage credit is claimed.

The arithmetic target is the whole proposition that, for every n and prime p, p divides the recursively computed primorial of n if and only if p≤n. The independently checked PA beta-coded product trace proves this equivalence for arbitrary natural indices (see immutable scope_primorial_bundle / task.json and Replay.lean), not a bounded enumeration. The stock native interpretation of the actual primorial computation is zero axiom and the full coded target is also zero axiom. Both directions of the full native raw Finset equality ↔ this arithmetic proposition are explicitly checked using actual Mathlib finite-set membership/extensionality. The native host interpretation discloses propext, Classical.choice, Quot.sound. Fresh opaque-inclusive transitive traversal excludes the original source proof and confirms coded target depends on the PA export.

Run verify-stock.ps1 -MathlibWorkspace <pinned stock Mathlib workspace>.
