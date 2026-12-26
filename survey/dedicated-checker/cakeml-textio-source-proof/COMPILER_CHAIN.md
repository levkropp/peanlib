# Exact compiler theorem and publication boundary

Pins: CakeML fdca1b784d46507b099f2641e32f013a042aacc4 (v3757);
HOL4 b92a6db59ff2b41870fb3481adec0323bdb8803f (paired release).
The official public regression job is https://cakeml.org/regression.cgi/job/3757.
The release's downloadable x64 tarball has SHA-256
df51c96c5e09bcb1d5940339565926a26dee82a182a31f59c2804c76eced92fa.
The executable extracted from it reports those pins and has SHA-256
7b9a7c217650c0e317201f2025d2790afa2a9815cd1aa4e05a5e81350323d43d.
The hashes identify actual tested bytes; they are not themselves proof terms.
Public artifacts comprise CakeML and Pancake binary distributions (no HOL
theory-object/heap downloads). Official regression job reported compiler/proofs
1h40m52s, peak 11GB, and x64 bootstrap proof 6h33m03s, peak 87GB. The local cloud
has 9.7GB RAM; do not attempt this full verification on it.

Upstream theorem coupling at the exact commit:
* compiler/proofs/compilerProofScript.sml, theorem compile_correct, states that
  for config_ok cc mc and compiler compile returning M_success(code,data,c),
  source semantics_init gives Execute behaviours, and for installed code/data
  and matching configuration machine_sem is included in
  extend_with_resource_limit behaviours. It does not say any externally
  observed executable equals code/data without the installation premise.
* compiler/bootstrap/compilation/x64/proofs/x64BootstrapProofScript.sml,
  theorem cake_compiled_thm, instantiates compile_correct_eval against
  compiler_compiled and the source bootstrap compiler semantics, using x64
  initialization/config/backend and compiler instance facts. The separate
  compile_correct_applied theorem relates machine_sem to the bootstrapped
  compiler program for repl_ready_to_run and nonfailure premises.
* examples/lpr_checker/array/compilation/lpr_arrayCompileScript.sml and
  examples/lpr_checker/array/compilation/proofs/lpr_arrayProofScript.sml
  show application-level proof: compiler evaluation of exact AST to
  assembly, then MATCH_MP compile_correct with that exact compilation
  theorem and a source-semantics specification.
* Our exact compiler parser roundtrip theorem and no-premise translator
  Arrow theorem already link the application AST to verify_generic.
* Our generic_authorized_sound/host_sound link exact authority-prefix and
  proof bytes to a PA derivation and truth in the natural number model.
* To obtain a machine theorem, still prove actual IO wrapper source
  semantics, evaluate application compiler in HOL or establish an exact
  equivalent compiler-output theorem, instantiate compile_correct with the
  actual installation/FFI configuration, and validate host process-success
  and complete output. The platform FFI (C/OS), loader and input/output adapter
  require explicit assumptions/validation; actual x64 application binary
  provenance isn't obtained merely from a successful compiler CLI run.
  Exact binary compilation and source-to-parser equivalence are different
  accomplishments, not substitutes for a local application machine theorem.
* Host must separately authenticate the exact intended task's authority
  stream; generic_host_sound requires parse_target_stream auth = SOME expected.
  The generic checker intentionally accepts multiple valid authorized formulas,
  since an unauthenticated party may not choose which target is authorized.
  Successful exit and exact echoed entire auth+proof input with delimiters
  are required; a resource-limited execution/prefix cannot satisfy this gate.

Production stock Lean remains unchanged. No generic CakeML result establishes
an exact Mathlib source theorem without independent stock source match.
