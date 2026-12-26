# Three exact Lucas–Lehmer scalar identities

This packet gives three exact Mathlib source theorems, with all original binders, including modulus q=0:

* LucasLehmer.X.coe_mul
* LucasLehmer.X.coe_natCast
* LucasLehmer.X.α_pow

The first two use the actual PA signed scalar embedding calculation, as balanced natural difference coordinates, and the PA uniqueness of the natural remainder graph for the cast. The integer modulus-zero case and every positive modulus are interpreted through the original clean native cast definitions. The native proof actually consumes the checked PA coordinate/remainder law.

For alpha = sqrt(3), the natural-coordinate power recurrence starts at (1,0) and maps (a,b) to (3*b,a), without reducing modulo any modulus. The separately checked first-order PA trace theorem establishes that the even and odd rows 2*k and 2*k+1 have coordinates (3^k,0) and (0,3^k), respectively, using the actual PA exponentiation graph. A separate unconditional PA theorem proves that complete finite beta-coded traces with those terminal coordinates exist for every k. The clean signed-pair embedding and already checked PA pair multiplication from checked-lucas-closed-form-cohort then identify the original alpha and triple powers in every native X q, including X 0. No use of the original source proof.

All three canonical receipts use official stock Lean 4.33.1 and checked candidate 0635186e36a48abecdb8b6631ecef31db10b353a. The complete odd-coordinate existence receipt is a separate mathematical auxiliary; the other two PA certificates are consumed by the exact native source proofs and checked in each fresh audit. Each original type uses [propext, Quot.sound]; all three saved normalized source theorems have no axioms. The fresh verifier independently checks each unmodified original typed-let kernel assignment, exact source identity, opaque transitive original theorem exclusion, and actual PA certificate lineage.

To reproduce the PA receipts, copy the generator scripts to an isolated .work/lucas-alpha-cast158 directory under a Peanlib checkout and run casts.mjs, alpha.mjs, and alpha-total.mjs with PEANIS_FAST_ROOT_V3 set to the above pinned checker. To compile the native source, first rebuild the already published checked-lucas-closed-form-cohort with its build-exact.mjs; then use the same stock Mathlib and Peanis library paths and add its build directory to LEAN_PATH. Compile LLCastsReplay, LLCastsExact, LLAlphaReplay, and LLAlphaExact in metadata order, and run the three Fresh_*.lean files in independent fresh stock invocations. The canonical receipts and deterministic namespaced standalone replays are supplied in evidence. No compiled object files are required or supplied.
