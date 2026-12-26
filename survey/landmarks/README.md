# Landmark theorems and PA strength

The landmark tracker is separate from the strict global Mathlib source
coverage denominator. It contains all 100 numbered items in the pinned
Mathlib docs/100.yaml registry, the Top 500 ranked problems, and explicitly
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
  external first-order Lean formulation (linked, not a Peanis bridge);
  partial; mathematical expressibility not yet machine-checked;
  candidate; unreviewed; or foundational schema.
* PA proof: an exact all-declaration landmark match; partial exact
  evidence; PA certificate awaiting original type; not verified; documented
  unprovability in PA; or foundational rule. Definitions are not proof slots.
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
literature-supported boundary examples. Their first-order Lean formulations
are linked to pinned external source files. Peanis itself proves consistency
of its calculus in Lean, but its self-checker formula is second-order, not
yet a checked first-order bridge to Con(PA). Goodstein and Paris-Harrington
are formalized externally in the experimental GoodsteinPA project, whose
pinned CI reports success; we have not independently replayed that external
project. None is an extra source theorem slot.

The distinction between growth and PA strength also has a positive example.
The pinned Mathlib [non-primitive-recursiveness theorem](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Computability/Ackermann.lean#L340-L342)
shows that Ackermann is not primitive recursive, whereas Peanlib has a
[checked PA proof of its coded graph’s totality and functionality](../finite-data/ackermann-total/README.md).
By contrast, [Kirby–Paris (1982)](https://logic.amu.edu.pl/images/3/3c/Kirbyparis.pdf)
proves that universal standard Goodstein termination is not provable in PA.
The three exact Ackermann recurrence source ports are separate from the PA
graph construction; the latter is not an extra exact source theorem slot.

tools/landmarks.mjs derives each current source status from the same
audited inventory passed to tools/progress.mjs, including canonical and
supplementary exact names and pending counterparts. Generated
docs/landmarks.js is refreshed automatically by the normal progress
regeneration and checked by the standard release tests. Review
tests/landmarks-source.mjs and tests/landmarks-ui.mjs for status invariants
and UI regression tests. As the ledger grows, source-backed landmark
proof badges update without modifying the curated registry. Do not edit
the generated file manually.

## Top 500 ranked problems

The Top 500 collection is a separate source snapshot of the original
October 6, 2026 ranking, using the public [Konsti ProofAtlas explorer](https://top500.konsti.xyz/)
[JSON export](https://top500.konsti.xyz/proofatlas_top500_status.data.json)
updated December 21, 2026. The compact local sources/top500.json records
the source SHA-256, all 500 unique ranks and problem IDs, factual
titles/subjects, and reported claim/independent-check labels. The
original explorer distinguishes full claims, partial results, and
reports of independent checks; it has not itself replayed all proofs.
Our tracker also does not replay them, and no such report counts as an
exact PA proof or as independence from PA. The original unmarked
category includes partial results; here those four are shown separately.
As of this source snapshot, 165 full claims and 32 independently checked
reports are cited by the source. These are external status metadata, not
our own mathematical or PA verification.

The new Top 500 group starts with each PA formulation unreviewed or an
explicitly proposed mathematical arithmetic formulation. The sole Riemann hypothesis landmark is now rank 2, with its original
checked RH bridge and external research links maintained by
`survey/landmarks/top500-annotations.json`. The historical RH permalink
resolves to that same card. Related problem titles do not inherit proofs
from the earlier 100 list. Graham’s gcd conjecture is no longer a separate
landmark; its candidate finite-list encoding and squarefree special case
remain research leads for [the pinned source declaration](https://levkropp.github.io/peanlib/index.html#file=NumberTheory%2FMaricaSchoenheim&name=Nat.GrahamConjecture).
The 500 entries and the 100 entries may refer to the same mathematical
topic but remain separate ranked collection records; no double-counting
in source-slot coverage. ACL2/Nqthm is unknown for these new rows unless
specifically reviewed. The external rank/status snapshot can be refreshed
by downloading the same data URL into a work directory and running
survey/landmarks/import-top500.mjs with that JSON path; the import verifies
all 500 ranks and source counts. Then review actual target identity and
PA annotations before regenerating the dashboard.
