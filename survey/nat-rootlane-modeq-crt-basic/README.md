# Concrete Nat modular congruence and carry laws

The Nat congruence iff signed-difference divisibility reuses the prior independently checked PA signed congruence certificate (`modeq_auto_0c884883ada34103`). The bounded absolute difference equality additionally imports the independently checked PA small-divisor relation (`absdvd_auto_60a3985c7f624beb`); fresh comparison checks use of both PA exports. Modular addition carry/no-carry uses a new V3 independently checked first-order PA quotient-remainder uniqueness proof, including c=0 source host branch. Direct raw source declarations are used where actual source type dependencies are empty; the signed abs source retains its raw propext dependency and uses a zero-axiom normalized proof.

The separate CRTProjectionPilot is feasibility only, no coverage credit: direct arithmetic CRT value function is zero-axiom, but raw full variable-modulus CRT subtype projection does not kernel-defeq to a direct Nat ite.
