# Mixed signed magnitude/congruence and square comparisons: six exact source types

Pins: Lean 4.33.1, Peanis eeb77c79c5cb80abfa709301af9cc02f0c346081,
Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Depends on
existing signed representation, int-modeq-auto-cohort,
int-divmod-auto-cohort, and int-magnitude-auto-cohort.

Six distinct exact Mathlib source theorem types: Int.modEq_abs,
Int.modEq_natAbs, Int.abs_modEq_two; Int.natAbs_eq_iff_mul_self_eq,
Int.natAbs_le_iff_mul_self_le, Int.natAbs_lt_iff_mul_self_lt.
The first three use two new independently verified PA pins. The latter
three share the earlier distinct checked square PA pins from
int-tranche-two; their exact Lean aliases are separately proved
by directly importing the corresponding unconditional PA negative
export, with fresh actual raw source declarations and empty axiom
closures. Their original task/proof/replay/evidence paths are explicit
in the supplementary ledger and are not duplicated. In particular
these are not raw alpha-equivalent theorem duplicates: the new source
statements use Int multiplication rather than Int.pow, and the
independent constructor computation supplies the exact square magnitude
interpretation. Two named support facts (mulSelfMagnitude and castLeMag)
are audited zero axioms and are not coverage.

All six source types passed exact host comparisons and fresh checks:
two normalized abs-spelling imports have original raw [propext]
dependencies and actual kernel typed-let assignments at raw.type,
while four direct imports have empty raw-type dependencies and
zero-axiom freshly declared raw theorem. No additional premises;
saved proofs use unconditional PA exportedNegative, not source theorem
or ordinary EM export. Each receipt is validated using the actual
stock reportReplay+serialize. Only two new pins, three prior shared
pins (five distinct overall).

New modular arithmetic witness proofs use explicit sign cases only for
the modulus or absolute-valued input, leaving unrelated Int operands
as arbitrary raw coordinate pairs. Positive modulus branch is a
reflexive congruence; negative modulus branch swaps signed witness
coordinates. The modulus-two absolute-value congruence constructs
a witness from the magnitude. These are PA checked arithmetic proofs
and independently interpreted to the exact source forms.

New PA checker 1.64s for both distinct pins, new strict kernel/emit/replay
and exact host/fresh ran in overlapping worker pipelines. Earlier square
PA pins are pinned existing receipts, not rerun in this cohort. New
host proofs and raw declarations were independently kernel checked
against actual imported source theorem types.

For reproduction, verify the new task/proof pairs with pinned Peanis
and replay with pinned Lean and empty LEAN_PATH. Rebuild previous
IntMagnitudeBridge and IntMoreReplays modules first; compile AbsModReplay
and AbsModPort files and import their respective RawFresh and
NormalFresh modules independently. Compile MulSelfExact against the
prior IntMoreReplays module and fresh import MulSelfFresh. Merge the
cohort folder and append its six supplementary scope fragment entries
after deduplication. No global ledger edits or push included.
