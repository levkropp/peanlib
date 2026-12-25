# Peanis: dedicated CakeML/HOL4 checker research checkpoint
This is not a production verifier and is not a substitute for a standalone
stock Lean Mathlib source bridge. No new PA proof credit. HOL metatheory
does not add HOL axioms to any accepted PA theorem.

## Pinned provenance
- Peanis eeb77c79c5cb80abfa709301af9cc02f0c346081.
- Official CakeML release v3757, source fdca1b784d46507b099f2641e32f013a042aacc4.
  https://github.com/CakeML/cakeml/releases/tag/v3757
  x64 archive SHA256 df51c96c5e09bcb1d5940339565926a26dee82a182a31f59c2804c76eced92fa.
- Release's explicitly corresponding HOL4 source b92a6db59ff2b41870fb3481adec0323bdb8803f.
  Built standard kernel, no fast/cheat mode, partial core sequence with no helpdocs.
- Poly/ML v5.9.2 source 4557554077078decce4ce5f90da00a713cfc32e4.
  Built --enable-intinf-as-int.
- Official Lean v4.33.1 commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6.
- M14 candidate stream: 9956 rows, 111431 bytes, SHA256
  ec88482b27e9de2b981d477109c965565d8c83dec986c5a0ff38cda2cb86e516.
- Independent target-only authority from prior M14 stock source
  AuthorizedCarryTarget.lean, SHA256 c55be795563a4577495fc7bda7692569cdc80fa19beb9e22f8c94679eee52413.
  168 constructor rows and literal formula, no certificate authority.

## Actual executable prototype and measurements
checker.cml is a direct hand port of Peanis.Syntax/Kernel PA-only check
plus exact typed M12-CONSTRUCTOR-1 constructor stream parser. All 31
constructor clause tags and exact argument order are mechanically matched
against existing Lean M12 definitions and HOL4 reference with
constructor_tie.py. Exact LF, canonical decimal, prior indices, root type,
and bounded row count. Runtime list/array decoding and check are entirely
in CakeML; the native binary was compiled by the verified official release.
The hand-written application's universal correctness has NOT yet been
proved from its native semantics.

benchmark.json: 16 fresh process alternating ABBA each; same input; parse,
decode, check, response (no Lean theorem emission). CakeML median17.193ms,
existing source native Lean binary54.539ms (3.17x vs heavyweight import).
benchmark-lite.json: a fairer minimal native Lean check (import only exact
Peanis.Syntax/Kernel; same M12 executable decoder definitions extracted),
12 interleaved runs per binary during concurrent HOL builds. CakeML22.255ms,
minimal Lean27.726ms (1.25x), original Lean64.389ms. Native binary sizes
175064 bytes, 4456408 bytes, 120556912 bytes respectively. Most first
comparison gain is startup/import overhead. No full Peanlib acceleration
ratio extrapolated. Both checkers accept exact genuine receipt; reject 9
malformed/out-of-grammar/hole cases; differential 154 generated cases
(124 accept,30 reject, all same decisions) covers seven law kinds and
every PA proof rule and rejected set rules.

checker-bound.cml embeds ONLY the independently authorized exact literal
formula. target_tests.json shows original proof and distinct valid wrapped
proof accepted; a different *valid* PA theorem accepted by unbound checker
is rejected by bound checker. Wrong proof, wrong root, malformed LF reject.
No caller-supplied expected target or trusted proof bytes.

## Actual formal results
The official pinned HOL4 standard kernel compiled six theories:
peanisPa, peanisWire, peanisBytes, peanisSem, peanisEnd, peanisTarget.
Theorems check_sound, accept_sound, verify_sound, bytes_sound, derives_valid,
accepted_nat_valid, bytes_nat_valid, against_sound, wrong_target_rejected,
exact_authorized_rows. See actual audit logs: all reloaded theorem tags
contain only normal DISK_THM, no cheat/external oracle or explicit extra
axiom tags. Standard HOL foundations remain. Universal bytes_nat_valid
asserts verified model accepts only exact decoded closed first-order PA
formulas with PA derivations and truth under every Nat valuation. Explicit
de Bruijn substitution, seven arithmetic laws, induction, and all nine
PA inference rules proved. against_sound binds original expected formula
exactly. exact_authorized_rows computes the 168 target-only rows to
the literal authorized formula. These are HOL source semantic theorems,
not yet a theorem about native checker.cake.

Native Lean PortReference.lean separately proves exact specialized PA check
equals existing pinned Peanis.check .pa, accept equality, derivability, with
zero axioms in official Lean. Target literal authorizedFormula is axiom-free;
existing typed decoder's expectedTarget-definitional identity uses its
standard propext metatheory; not a PA premise.

## Remaining proof/compiler binding
The ongoing proof-producing CakeML translator build is not included as
completed. It must produce actual evaluation refinement theorems for the
HOL checker/decoder (and ultimately exact I/O program) and tie generated
machine code to those certified declarations. Hand source comparison or
successful compiler build alone does not discharge application correctness.
Need exact CLI/FFI byte transport and authorized task binding; machine
code theorem is subject to assembler/linker/FFI/hardware assumptions.
Candle is the separately verified HOL Light REPL and theorem-export
channel; not needed to run this specialized PA kernel.
Official docs: https://cakeml.org/ and https://cakeml.org/candle/.

## Reproduce
From official verified CakeML archive unpack; run make cake. Copy the
checker sources there and make checker.cake checker-bound.cake.
Run ./checker.cake < candidate.stream. The benchmark and differential
scripts assume the original workspace directory layout shown by their
relative fixture references; adapt paths only, not source bytes.
For Lean native checker build the source files under lean-native and
lean-lite with exact Lean v4.33.1: lean -o file.olean -c file.c file.lean
then leanc -O3 -c file.c -o file.o; link all modules with leanc -O3.
For HOL4, build Poly/ML and exact release HOL4 with
  poly --script tools/smart-configure.sml
  bin/build --seq=tools/sequences/upto-hol --no-helpdocs --selftest=0 -j2
Copy just the six *Script.sml model files (not the pending translator
script or Holmakefile) to an empty workspace and run
  Holmake -j2 peanisTargetTheory.uo
Load Audit.sml and TargetAudit.sml in HOL there. See the pinned code and
logs. No compiled binaries or object files are in this checkpoint.
