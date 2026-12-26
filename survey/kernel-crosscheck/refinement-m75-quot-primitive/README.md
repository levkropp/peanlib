# M75: checked concrete quotient reduction after cold normalization

M71 provided a checked quotient rule schema; M73 a restricted typed quotient
major cold head-beta normalizer; M74 a typed dependent surrounding-spine
transport, with explicit primitive proof and result-type conversion hypotheses.
M75 discharges both hypotheses by executable independently verified checks.

representativeArgs selects the actual fixed source quotient major position,
requires exactly a saturated Quot.mk head and one universe argument and
takes the concrete representative. It retains all earlier arguments and
all surplus arguments. checkedPrimitive chooses the exact independently
checked lift/ind schema, verifies universe arity and every level's
well-formedness, independently walks the dependent schema parameters,
performs checked beta instantiation on both rule sides, verifies every
surplus argument at its dependent domain, computes the actual pinned
sourceQuotReduce value, and checks both reconstructed source expressions
against exact syntax. Universal checked_primitive_sound proves typed
definitional equality at the normalized eliminator result type and retains
exact source result.

checkMotiveTransport independently infers the motive Pi type, rechecks the
major normalization at the actual domain, verifies exact motive application
types and the proposition result sort. motive_transport_sound establishes
definitional equality of the changed dependent result types, without any
caller-supplied semantic oracle. checkResultTransport accepts exact identical
result types or this independently checked proposition-motive conversion
at actual Quot.ind positions. It rejects unsupported converted result types
and does not claim generic conversion completeness.

checkColdElim combines M74 normalizeElim, checkedPrimitive and
checkResultTransport. The universal stock proof cold_elim_sound has no
assumed primitive equality nor type conversion: successful checked execution
implies the exact pinned-source rule selection after normalization and typed
definitional equality from the original whole quotient application at the
original result type. Actual open M71 lift and dependent-ind fixtures check
end-to-end (cold major). Fuel exhaustion, improper primitive kind, unnormalized
major and wrong universe arity reject. Thirteen fresh theorem audits: only
standard propext/Quot.sound (or propext alone); no custom axioms, sorry or
native_decide.

The proof concerns a conservative independent Lean4Lean syntax/evaluator
model using actual pinned rule schema and source grammar. Full Rust native
arena/closure/name/level/object readback, memo/alias identity, arbitrary
WHNF reduction branches, actual Rust evaluator/registration correspondence
and compiled executable soundness remain distinct unresolved obligations.
No Peanlib production switch or source-slot credit; no claim of absence of
Lean's standard axioms.

Reproduction stock Lean 4.33.1: use cumulative M71 compiled source modules
plus M73 QuotMajorWhnf.olean and M74 QuotMajorTransport.olean in LEAN_PATH.
  lean -o QuotPrimitive.olean QuotPrimitive.lean
  python check_source.py <pinned slean checkout>
run.sh records the exact cloud command. SourcePins.json pins full actual
whnf.rs and relevant source spans at a4a914958b8daf0f66f02625f6a7455b61d6ac00.
