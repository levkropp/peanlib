# M11 typed memoization and actual fixed-rule readback
Stock Lean 4.33.1 with audited Lean4Lean Basic/Lemmas, M7, M8, M10.
Memo.lean: context-sensitive positive state-threaded inference with
proof-bearing exact-key entries. List cache is correctness prototype only.
ArenaMemo.lean: actual Std.HashMap on universe/context/expression IDs,
with immutable arena view and proof-bearing entries. Always verifies
exact stored key, so wrong-bucket insertion declines even if lookup returns
a cell. liftEntry requires old meaning preserved plus environment inclusion;
no stale negative cache. CacheTrial records finite VM diagnostic only;
rejectWrongKey is universal stock theorem. Metatheorems standard only.

RuleBinding.lean: exact immutable ticket readback, type is Eq with exact
lhs/rhs IDs, proof is rfl or Eq.refl on same type and universe levels,
witness exactly either side. Rejects malformed authority list.
Raw parameter projection is scoped by source & declaration. The authority
must be the actual M11 authenticated fixed Rust session, not arbitrary
constructed tickets; source/arena projection proof is separately M8b/M11.

ActualRuleRead.lean: generated 176 actual projected root rows across 44
exact reflexivity rules exported directly by official stock lean4export.
Both input SHA hashes and generator retained. Python extraction is a
diagnostic, not a trusted source correspondence proof. Stock theorem
actual_44_rules (ordinary decide, no native_decide) confirms all 44 readback
tickets are admitted by typed rule projection. Decoder agent has independently
matched all exported declarations and fixed rule authority. This is not
an end-to-end acceptance theorem for Replay. No performance guarantee:
actual cache is not yet wired into all recursive evaluator operations.