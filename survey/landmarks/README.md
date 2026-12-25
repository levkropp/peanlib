# Landmark theorems and PA strength

The landmark tracker is separate from the strict global Mathlib source
coverage denominator. It contains all 100 numbered items in the pinned
Mathlib docs/100.yaml registry, plus selected PA questions and explicitly
documented examples of PA nonprovability. The pinned registry SHA-256 and
revision, names, external links, and curated classification are recorded
in sources/landmarks.json. The supplied Wiedijk list excerpt records
44 ACL2 and 4 Nqthm mechanizations. These are promising porting leads,
not PA derivations: ACL2 assumes an induction scheme below epsilon-zero,
can extend its logical theory, and ACL2(r) changes the underlying logic
to support real analysis. See [ACL2 soundness](https://acl2.org/doc/index-seo.php?xkey=ACL2____SOUNDNESS).
The current [Lean 100-theorem site](https://leanprover-community.github.io/100.html)
may list external or more recent formalizations, which do not become
declarations in our pinned Mathlib source inventory.

Three independent axes are intentionally maintained:

* Formulation: checked source match/explicit reviewed arithmetic bridge;
  partial; mathematical expressibility not yet machine-checked;
  candidate; unreviewed; or foundational schema.
* PA proof: an exact all-declaration landmark match; partial exact
  evidence; PA certificate awaiting original type; not verified; or
  foundational rule. Definitions are not proof slots.
* Strength: verified in PA; not established; or a **documented external**
  PA nonprovability result with the relevant assumptions. Independence
  from another theory is not PA nonprovability. No failure to find a
  proof is grounds for marking unprovable.

For the 100 list, the scope is the actual named declarations, not a
convenient specialization or merely a related theorem. For example,
Nat.primeFactorsList_unique is exact, but the general unique-factorization
declarations alongside it remain distinct; the landmark is only partial.
The mathematical propositions can be arithmetized, sometimes by different
natural-number encodings. Stronger analytical and arbitrary-structure
statements are candidates/unreviewed, not proven inexpressible. The
Riemann hypothesis has a separate checked arithmetic formulation but an
open PA proof question. Con(PA), standard Goodstein termination, and the
strengthened finite Paris–Harrington statement serve as separate
literature-supported boundary examples. None is an extra source theorem
slot.

tools/landmarks.mjs derives each current source status from the same
audited inventory passed to tools/progress.mjs, including canonical and
supplementary exact names and pending counterparts. Generated
docs/landmarks.js is refreshed automatically by the normal progress
regeneration and checked by the standard release tests. Review
tests/landmarks-source.mjs and tests/landmarks-ui.mjs for status invariants
and UI regression tests. As the ledger grows, source-backed landmark
proof badges update without modifying the curated registry. Do not edit
the generated file manually.
