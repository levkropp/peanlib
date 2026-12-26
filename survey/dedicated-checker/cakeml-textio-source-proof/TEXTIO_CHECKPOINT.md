# Exact-pinned CakeML/HOL4 actual application I/O source proof

This is the natural endpoint of the bounded application-source proof build,
not a machine-code correctness claim and not authorization for production.
It extends the generic translation and exact-authority checkpoint previously
frozen on the same pinned official source, with actual characteristic
formula semantics for the real TextIO application closure.

Pins: CakeML release v3757 fdca1b784d46507b099f2641e32f013a042aacc4,
companion HOL4 b92a6db59ff2b41870fb3481adec0323bdb8803f,
Poly/ML 5.9.2 source 4557554077078decce4ce5f90da00a713cfc32e4.
No cheats/external oracles. Standard HOL foundation remains trusted.
Upstream official TextIOProof built in full, 11m31s on resource-limited cloud;
inputAllFrom_NONE_spec and print_spec pass actual reload audit. The application
extends already verified TextIOProg and avoids unrelated final standard basis
socket/AST proof build. No x64 backend/bootstrap theorem build attempted.

Actual theorem in peanisTextIOSpecTheory (ordinary exported theory):

  stdin_content iofs = SOME text ⇒
    app p pa_main_v [uv] (STDIO iofs)
      (POSTv rv. &UNIT_TYPE () rv *
        STDIO (add_stdout (fastForwardFD iofs 0)
          (record_text (implode text))))

This is a characteristic-formula theorem about actual CakeML function
application and precise modeled STDIO state, not a test or a hand-written
semantics sketch. It uses official TextIO inputAllFrom_NONE_spec,
proof-producing translation of record_text, and official print_spec.
The actual record_text_certificate translator theorem was checked with
no hypotheses; text-to-byte theorem record_text_bytes exactly relates
returned record string to generic_record including exact input echo and
footer, for acceptance and rejection. generic_host_sound links exact
record and successful status to derivability and Nat truth for the exact
independently authenticated target, not an input self-asserted authorization.

peanisTextIOASTTheory saves exact io_declaration_state from translator state,
io_decls (the declaration AST binding pa_main_v), io_main_program (same
declarations plus explicit pa_main () call), and io_program_parser_input
for the official logical S-expression serialization roundtrip. The appended
call is the standard main-call declaration shape. The full actual
148-declaration (nested module declarations included) HOL program AST was
extracted from io_main_program_def, not generated independently from source
text, as peanis-actual-textio-hol-ast.txt (1,831,108 bytes, no depth
truncation indicators), SHA256
af63e94ed87d2e5eeaa661a8e911bd8a9b0d53d825b275d5db5fb39b8813bd77.
Its logical compiler input is io_program_sexp. This is an exact HOL AST text
extraction, not a claim that the whole logical serialization was evaluated
to a separate executable input file or a new machine binary. The earlier
generic-wrapper.cake was compiled from a different, manually appended I/O
wrapper; this theorem does not retroactively certify that binary.

Eight theorem reloads all show hypotheses=0, normal DISK_THM tag and no
extra axioms. This includes the actual application I/O proof, the closure
environment theorem, actual official TextIO specification, generic output
byte correspondence and soundness.

Remaining boundaries: instantiate actual whole-program semantics with the
correct basis FFI oracle/initial state and runtime main call, evaluate exact
application compiler output in HOL or establish equivalent exact compiler
result theorem, instantiate official compiler correctness and installation
premises, justify actual Linux FFI/loader/platform/adapter, and bind actual
native machine bytes. Host independently pins expected normalized task
authority, exact proof bytes, successful process exit and full byte receipt.
Do not use this source proof as a substitute for application machine theorem
or stock Lean source match. See COMPILER_CHAIN.md and exact regression
job https://cakeml.org/regression.cgi/job/3757: full compiler proof 11GB,
bootstrap x64 proof 87GB exceed local 9.7GB RAM. Native generic checker was
~1.51x slower CPU than same-work stock-native Lean on large fixture.
Production remains stock Lean v0.0.3; no PA/Mathlib progress credit.
