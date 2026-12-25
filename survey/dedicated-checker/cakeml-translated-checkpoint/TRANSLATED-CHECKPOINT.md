# Peanis: actual proof-producing CakeML translation checkpoint
**No native application end-to-end theorem yet; no production switch.**
Exact source pins: CakeML v3757 fdca1b784d46507b099f2641e32f013a042aacc4,
official release companion HOL4 b92a6db59ff2b41870fb3481adec0323bdb8803f
standard kernel, compiled with Poly/ML v5.9.2
4557554077078decce4ce5f90da00a713cfc32e4. Official Lean v4.33.1
819816b2e0a3bf405af45ae5c7af2491d8f5bee6; pinned Peanis
eeb77c79c5cb80abfa709301af9cc02f0c346081.

## Actual completed source-to-program verification
The exact official CakeML translator dependency chain was built from pinned
source using ordinary HOL proof checking (not fast/cheat). The translator
synthesized the full PA-only check and accept core, including substitutions,
induction, scoping and first-order grammar. Actual theorem:
check_certificate: Arrow PCERT (Arrow (LIST PFORM) (Arrow PFORM BOOL))
                   check check_v
accept_certificate: Arrow PFORM (Arrow PCERT BOOL) accept accept_v
The context map and membership were replaced only by exactly proved
equivalences (upstream MEMBER_INTRO, local map_up_eq).

The same translator subsequently synthesized the entire authorized byte
checker, including exact lexical parser, typed 31-constructor data
decoder, verified efficient sptree prior lookups, exact immutable target,
and recursive PA verifier:
verify_certificate: Arrow (LIST_TYPE NUM) BOOL verify_authorized
                    verify_authorized_v
There are zero hypotheses, no side conditions, no cheat/external oracle
or explicit extra axiom tags (normal DISK_THM only; standard HOL base).
Official sptree lookup/insert definitions and its independently translated
EVEN theorem were used exactly, preserving their recursive induction.
The checker theorem verify_authorized_sound gives the exact selected
immutable formula, closedness, PA derivation, and standard Nat truth.
The host record model then requires successful termination and complete
exact output binding fixed authority + full supplied proof bytes. The
source model rejects partial outputs, wrong supplied stream/authority or
resource failure even if a prefix looks valid. The hand-source record
prototype demonstrated these tests, but its I/O bridge is not the final
verified machine-code application theorem.

## Exact certified generated AST and serialization
peanis-core-certified.sexp 17,464 bytes SHA256:
0869ffb916745aa3cdccda013ad3d1604947ace2f9c578cef9836513fcf4b5a0
peanis-authorized-certified.sexp 77,948 bytes SHA256:
8d1959e9607e35230e42dd9d98b9e93744fb4cd9663647fc00fbd645a52bd7de
peanis-authorized-hol-ast.txt (direct HOL term print) SHA256:
735b7df8e554260abf36e9d554a836ecc45b7e7f62b56c7bb370ace682133c55

These are actual HOL verified serialization output, not unproved
pretty-printer guesses. exact_serialized_ast proves the full string
evaluation; verified_compiler_parser_input proves actual compiler frontend
mlsexp.parse then ast_sexp.to_dec_list returns exact generated AST. Compiler
source pinned compilerScript.sml SHA
a00853865bc4af3c75f7376ff4139570cf454e953e1673bcb83ef8f64a2d03a7
defines parse_sexp_input with exactly those two operations.
peanisCoreExport similarly proves exact parser identity for the core AST.
All these theorem hypotheses and oracle tags independently audited.
Actual source model tag creation checks cover 19 core properties before
theory export. See previous source-only checkpoints for detailed
benchmarks and axioms; the input stream fixture remains exact M14.

## Scope / next boundary
This packet is a checked application-specific semantic translation and
exact compiler-input artifact, not machine-code theorem or I/O proof.
The actual application-specific I/O semantics must bind the exact input
and complete acceptance record (header with target authority hash +
whole supplied input bytes + footer). The host accepts only successful
exit with exact whole stdout; resource failure or prefix is never accepted.
Then compile that exact AST in logic via official eval_cake_compile_x64,
compose semantics theorem, compile reduction and upstream backend
correctness theorem (lpr_arrayCompile/Proof templates). Platform, FFI,
assembler/linker and byte adapter assumptions remain explicit.
Official dependency graph estimates 128 remaining theory files for
in-logic x64 evaluator, 201 for x64 proof configuration; TextIO/basis
I/O prerequisites are under construction. Machine-code proof is not
claimed yet. No compiled binary or compiled HOL/Lean object files included.

Prior release remains stock Lean only. No Peanlib port/source-bridge
credit conferred by this research. See https://cakeml.org/ for official
compiler theory, https://github.com/CakeML/cakeml/releases/tag/v3757 for
the exact release and HOL pin.
