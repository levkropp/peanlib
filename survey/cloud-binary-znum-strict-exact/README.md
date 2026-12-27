# ZNum strict ordered ring

Complete exact original Mathlib `ZNum.isStrictOrderedRing` with 13 first-order PA laws; signed pair multiplication associativity, commutativity, and distributivity are directly transported from six checked polynomial identities, not borrowed from an axiomatic ring instance. The arithmetic and prior binary cast correspondence are independently checked in stock Lean.

`FreshZStrict.lean` verifies the entire pinned original type by kernel definitional equality and exact typed assignment, requires the actual PA export and verification roots, and excludes the original source theorem transitively through opaque declarations. Raw original type depends on `propext`, `Classical.choice`, `Quot.sound`; saved theorem and fresh imported proof have no axioms.

No compiled artifacts are included. Reproduction uses the pinned official stock Lean toolchain and Mathlib source cache; compile the listed support modules in the build script before the native bridge.
