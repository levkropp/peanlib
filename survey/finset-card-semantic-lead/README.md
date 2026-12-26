# Verified PA semantic equivalence: full Finset.card_le_card

Separate semantic tier, **not an exact port**. The original stock Mathlib theorem has full universal type parameter and arbitrary finite sets with inclusion. This packet preserves those parameters and proves both directions of equivalence to the PA sentence quantified over natural numbers m,n,a,b: a finite beta-encoded functional map from m indices into n indices that is injective implies m≤n. The coded target is the PA certificate projection finite_injection_size, checked by the official Peanis checker and axiom-free stock Lean replay (no slean). A separate PA beta_append certificate enables encoding the actual finite index map.

## Source-to-code and back

* Finset→code: enumerate each finite set by its subtype equivalence with Fin(card); conjugate the inclusion map through the enumerations. Encode the finite function as a beta table with the PA append certificate; the host bridge proves the map bound and injectivity from the original inclusion. Apply the coded InjectionLaw.
* Code→Finset: read each beta cell as its remainder modulo the strictly positive modulus. PA premises give a well-defined injective map into Fin n. Use its finite image (in ULift(Fin n) to preserve the raw universe parameter) as the smaller Finset and the complete universe as the larger one. Image cardinality is m, full universe cardinality n. Apply the raw proposition to derive the coded inequality.

The raw-to-coded and coded-to-raw Lean proofs use host [propext, Classical.choice, Quot.sound]; these dependencies remain explicitly disclosed, and no exact/zero-axiom raw port is claimed. The coded PA statement/proof uses none of them. FreshSemantic.lean reconstructs the original pinned source's type under an explicit universe parameter, checks the entire raw equivalence against that type in the official Lean kernel (Kernel.isDefEq and typed-let Kernel.check), and recursively rules out any occurrence of the original source theorem in the equivalence proof/declaration closure. RawTypeAudit.lean independently obtains the source type dependency set.

To rerun, invoke verify-stock.ps1 with the pinned Mathlib Lean workspace. This verifies source files and PA receipt hashes and runs the stock standalone replay and original source comparisons. The arithmetic task seed is reproduced by running plan.mjs from this path in the Peanlib repository, using tools/finite.mjs and the PA library. Both directions retain arbitrary finite carrier and cardinalities rather than specialize a source theorem.


The independent fresh source-exclusion traversal explicitly includes stored theorem and opaque values via Lean ConstantInfo.value? true, rather than the default definition-only accessor. It also traverses both the equivalence type and proof expression.
