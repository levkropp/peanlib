# Full first-order PA proof of quadratic reciprocity

A complete closed PA theorem, independently checked in stock Lean 4.33.1.
For every pair of distinct odd natural primes p and q, there exist the exact
quotient graph values L=floor(p/2), M=floor(q/2) such that

    Even(L*M) iff ((exists x, x*x congruent q modulo p)
                   iff (exists y, y*y congruent p modulo q)).

Here congruence is an equality of two balanced natural multiples; primality,
quotient graph, square-residue existence and parity are first-order PA formulas
using only natural arithmetic. This is the classical quadratic reciprocity law.
The full formula is pinned in evidence/full-target.json, and QRFormalLinks.lean
proves exact Form equality and an unconditional Derives .pa [] fullTarget,
including scoped/first-order flags. Its four independent stock audit lines are zero.

The four new standalone PA receipts are Gauss's sign power congruence,
Eisenstein parity, the closed floor-sum rectangle theorem, and the terminal
composition. The earlier independently verified eight-component Euler
criterion formal derivation is reused at its exact discharged formula. The
terminal is explicit about all four previous formulas; the stock formal
Derives.app derivation discharges each, including the complete earlier Euler
criterion derivation. Component-index.json pins all 12 actual canonical receipts,
proof/replay hashes, exact shared prelude and dependency formulas. Earlier eight
component paths refer to the public checked-quadratic-criterion-cohort evidence
and are not duplicated. All four new receipts have exactly the same V3 prelude.
No extra premises, host theorem use, trusted native shortcuts or source theorem
proof imports.

Reproduce: compile the prior exact public Euler criterion evidence stack in a
private build directory with its original Replay.lean as anchor (matching
prelude SHA 327e70ff0b5136e6e25e7fb6dddd26b71215a1aa94d513629d00dcbb83f2fb15).
Compile QRGaussLinked, QREisensteinLinked, QRFloorClosedLinked, QRTerminalLinked,
then QRFormalLinks, with prior compiled modules on LEAN_PATH. Run each with
ordinary stock Lean 4.33.1; the linked sources are deterministic exact namespace
replacement of canonical Replay proof block, and the formula renderer verifies
all antecedent identities before writing the formal links. Source-only archive.
No exact Mathlib source-slot credit is claimed by this standalone landmark packet.

The native source/semantic bridge is a separate follow-up. The generators retain
original .work layout imports; exact sources are included for transparent proof
reproduction and may need deterministic path relocation only.
