# Normalized exact broad arithmetic operation graph ports

This supplement contains only the broad natural/Fin graph candidate source
types that could be matched to zero-axiom normalized original theorem
spellings. Raw source type dependencies are NOT filtered or claimed absent.
The source type can contain nonzero axiom dependencies in definitions,
typeclass instances or proof fields despite being definitionally equal
to a normalized clean theorem type.

Every normalized record copies the independently verified immutable PA
task, checked submission, standalone stock Lean replay, arithmetic
interpretation and checked GraphSupport module from the original broad
scanner's PA receipt. Its FinExact.lean declares the normalized exact theorem
and directly uses Replay.arithmetic plus the constructive graph/equality
interpretation. This is never a reuse of the original Mathlib theorem proof.

CheckFinExact.lean freshly imports the normalized module; audits the actual
proof reference to Replay.arithmetic and lack of source theorem proof reference;
collects and prints the complete source type dependency array; requires the
saved normalized proof's axiom array to be empty; and checks Kernel.isDefEq
between the actual original and normalized types followed by Kernel.check
of a typed let assigning the normalized theorem to the original unmodified
source type. The raw dependency array, normalized exact theorem spelling,
different fresh check kind and hashes appear in entries.json. Each record also
includes ExactImport.log, the unfiltered actual fresh audit output.

To reproduce a record, clear LEAN_PATH/LEAN_SRC_PATH, build Replay.olean and
GraphSupport.olean from the corresponding Lean files, then set LEAN_PATH to
the evidence directory and compile Arithmetic.lean to Arithmetic.olean.
Append pinned Mathlib dependency paths, build FinExact.olean and run
CheckFinExact.lean. The exact logs must match the published source type
dependency array and empty normalized saved proof array. The raw type match
and assignment are actual independent kernel checks.

normalize.mjs is the separate regeneration script operating over the private
broad graph worker output directory .work/fin-graphs5, including previously
verified PA receipts whose original-type declarations did not satisfy the
strict raw zero-axiom audit. It reuses the private previously verified
compiled objects only for normalized exact compilation and fresh checking;
the shipped evidence is independently reproducible from the source files.
Only verified records appear in this normalized supplement, never failed
templates or candidates.
