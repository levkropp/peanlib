# Nat.Prime.emultiplicity_pow: full semantic-equivalence proof, no exact credit

For prime p, encode emultiplicity by 0 for infinity and v+1 for finite exponent v. E(p,n,x) is the complete first-order input-to-code relation, with zero input top and otherwise the existing finite valuation graph. M(k,x,z) is finite exponent scalar multiplication on codes: k=0 implies z=1, even if x=0 (zero times infinity); k≠0 and x=0 imply z=0; k≠0 and x≠0 imply z+k=k*x+1.

The full PA theorem universally quantifies p,m,k,n,x,z, assumes primality, the actual PA power graph Pow(m,k,n), E(p,m,x), and E(p,n,z), then proves M(k,x,z). It uses genuine induction to prove finite valuation of arbitrary powers for nonzero base via the checked prime product-add graph, and handles zero-base/zero-exponent cases explicitly. Its actual native full original source is equivalent in both directions using the generic finite valuation-to-emultiplicity theorem, native zero/top theorem, injective extended-code decoding, and complete Pow graph. Original proof excluded transitively through opaque declarations. Native interpretation retains all disclosed axioms; PA coded theorem and six standalone exports have zero. No exact credit.

Run verify-stock.ps1 -MathlibWorkspace <pinned Mathlib workspace> independently.
