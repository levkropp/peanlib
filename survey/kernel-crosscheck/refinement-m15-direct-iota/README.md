# M15 ordinary tagged-Rust recursor iota source refinement
Exact upstream v4.33.1-slean.1.16.0 commit a4a914958b8daf0f66f02625f6a7455b61d6ac00;
whnf.rs SHA 6D1C086995A1398B6C0578F00B028A17F4CA57C085D62488248E6889E64C428E,
nbe/mod.rs 855C446939A74FCCE63FE4BCABC9A66C50D97D2B220BD01D93A4C839F0591C8D,
slean-term/decl.rs C220CC5FB1B4919989F907104C09E6BE1C81EC16CED51680678A1F360547550C,
eval.rs 9B0AA34D4F37A9409C46D5D2C5E05BFDB85BEE08F6DE1EEBC4B0E29E353314F2,
arena.rs 4E837477448F067868F83EC3632ACAE5DF0F22F2FD3CF68151FAC518F7E8CCD6
(see actual source hash audit; arena hash printed separately).
Core files diff against exact pinned commit clean. Rust source_tie.rs
recognizes the actual specific ordered source fragments and emits Lean
SourceExtract.lean definitions for index arithmetic, slices, short
spine publication, envRun/frameCount/EMPTY. Extracted bodies retained as
exact diagnostic source texts with body FNV logs; full source SHA pins
separate. This is explicit narrowly scoped source recognizer/translator,
NOT a complete proof of arbitrary Rust semantics or the release binary.

IotaSource proves exact ordinary rule_index first-match, selected rule
identity and earlier misses, immutable cache result conditional,
parameter/motive/minor prefix, index/major displacement, field suffix
from constructor params+fields, exact args after major, compact native
Nat zero/succ predecessor and disabled literal. Uses source-generated
index/slice definitions. Non-K ordinary normalized constructor view,
not general K, struct eta, string, quotient or malformed metadata.
Source helper/arena contracts explicitly required.

RecursorRules: all 15 fully generic stock rfl equations for actual
Term (5), Form (6), List (2), Nat (2), zero axioms. ActualRuleRhs
stock reads actual recursor/constructor metadata, validates raw universe
renumbering, safe non-K, parameter+field counts and raw RHS binder count,
constructs exact raw LHS from recursor prefix and ctor parameter/field
positions. Stock Kernel.check and Kernel.isDefEq check raw RHS, exact
source-assembled LHS and both types against each closed generic rfl
equation. All 15 pass. Not merely detached recursor statement. Actual
fixed Rust baseline's matching raw metadata authority separate M11/M16.

SemanticBridge/OrdinaryStep: typed dependent raw RHS application including
surplus args, exact candidate and source RHS readback checks, typed
bounded reduction of lhs wrapper, exact compact constructor Nat erase
comparison. sourceIota performs actual source assembly then selected
authenticated typed equation, positive results carry declarative
Lean4Lean.IsDefEq proof. Major-premise typed congruence and transitive
composition exposed for actual normalization (normalization itself not
universally discharged). ActualSourceIota stable-only real-rule
projection tests return typed exact raw iota equality for actual
Term.zero/Term.succ, Form.imp, List.cons, Nat.succ compact #24, all with
function-valued motive + surplus application. Full five-rule source
selection succeeds; wrong source raw result rejects.

ShortSpine proves source short mk_apps (<=32 arguments) exact hash-hit
guard content readback, publication append/slice, and extension order;
no hash trust, allocation/valid arena premise. BetaReadback proves actual
closed RHS Lambda readback with empty environment, raw beta telescope
consumption and pushAll frame/run reversed environment order, capture-free
substitution equality via existing M7 Lean4Lean inst_lift_cons.
ClosureSupport proves exact independent VExpr free-read set and
substitution agreement/closed-empty readback. CoreEval proves structural
core eval semantics under level/env/arena/helper contracts, raw reverse
application spine order, closure trim preservation. All proofs stock
official 4.33.1, standard metatheory only (propext/Quot.sound/choice);
never imports admitted Theory.Inductive. Stable-only source and exact
stock actual rule metadata no candidate proof dependencies in these
tests.

Remaining trust boundary: concrete Rust operational semantics/executable
source-to-binary refinement, actual arena allocation/frame conditions
and exact read-set metadata/cache invariants, full evaluator whnf/defeq/
typing acceptance and K/eta/projection/long-spine/inductive cases. This
is not a verified slean kernel, does not approve Peanlib slean usage.
M14 official stock direct proof generator remains separate trust-preserving
research path; production pinned stock policy unchanged.