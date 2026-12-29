# Prime progression arithmetic research — mod 3,4,6 residue −1

This staged research packet has nine independently stock machine-checked first-order PA theorems, no exact or semantic Mathlib source credit. For each m in {3,4,6}:

1. If a*b ≡ −1 mod m, one of a,b is ≡ −1 mod m. The proof exhausts finite residue pairs using actual PA division and congruence laws; no external evaluator is trusted.
2. Every n ≡ −1 mod m has a prime divisor p≡−1 mod m. Complete object-language strong induction splits composite factors into smaller factors, then transports the prime divisor to n.
3. For every natural bound n, there is a prime p>n with p≡−1 mod m. Euclid's construction chooses t=m*n!−1; the preceding prime-divisor theorem produces such p|t, and if p≤n it would divide m*n!=t+1 and hence 1, contradiction.

The actual PA bundle is accepted by Peanis v0.0.3 0635186e36a48abecdb8b6631ecef31db10b353a and official Lean 4.33.1, input/output theory PA, full independent standalone replay and all six zero-axiom declarations. Negative translation is the unconditional exported proposition; no constructive witness extraction claim is made. This is an elementary partial arithmetic progression result, not the generic Dirichlet theorem nor a new-math claim. Existing +1 residue arbitrary modulus entries are not duplicated.

The exact actual accepted formulas and task/proof/replay hashes are independently audited by audit-target.mjs. The accepted receipt is retained unchanged. The generator can regenerate the proof request; the separate native count package is also available. No Mathlib source credit. 

