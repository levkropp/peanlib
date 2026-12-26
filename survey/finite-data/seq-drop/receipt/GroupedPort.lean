import Lean.Util.CollectAxioms
import Mathlib.Data.Seq.Basic
import Replay
namespace Peanlib.FunctionIterate
open Function
universe u v
abbrev C := type_of% Replay.exportedNegative
theorem addComm (c:C) (a b:Nat) : a+b=b+a := Decidable.byContradiction (fun no=>c (fun h _=>no (h a b)))
theorem addSucc (c:C) (a b:Nat) : a+b.succ=(a+b).succ := Decidable.byContradiction (fun no=>c (fun _ r=>r (fun h _=>no (h a b))))
theorem mulSucc (c:C) (a b:Nat) : a*b.succ=a*b+a := Decidable.byContradiction (fun no=>c (fun _ r=>r (fun _ r=>r (fun h _=>no (h a b)))))
theorem mulComm (c:C) (a b:Nat) : a*b=b*a := Decidable.byContradiction (fun no=>c (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun h _=>no (h a b))))))
theorem addAssoc (c:C) (a b d:Nat) : (a+b)+d=a+(b+d) := Decidable.byContradiction (fun no=>c (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun h _=>no (h a b d)))))))
theorem addZero (c:C) (a:Nat) : a+0=a := Decidable.byContradiction (fun no=>c (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun h _=>no (h a))))))))
theorem mulZero (c:C) (a:Nat) : a*0=0 := Decidable.byContradiction (fun no=>c (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ h=>no (h a))))))))
end Peanlib.FunctionIterate

namespace Peanlib.SeqDrop
open Stream' Stream'.Seq Peanlib.FunctionIterate
universe u
theorem dropReadPA (c:C) {α:Type u} (s:Seq α) (n m:Nat) : (s.drop n).get? m=s.get? (n+m) := by
  induction n generalizing m with
  | zero=>rw [addComm c 0 m,addZero c];rfl
  | succ n ih=>
    change (s.drop n).get? (m+1)=s.get? (n.succ+m)
    rw [ih]
    have e:n+(m+1)=n.succ+m := (addSucc c n m).trans ((congrArg Nat.succ (addComm c n m)).trans ((addSucc c m n).symm.trans (addComm c m n.succ)))
    rw [e]
theorem dropAddPA (c:C) {α:Type u} (s:Seq α) (m n:Nat) : s.drop (m+n)=(s.drop m).drop n := by
  induction n with
  | zero=>rw [addZero c];rfl
  | succ n ih=>rw [addSucc c];exact congrArg Seq.tail ih
theorem dropTailPA (c:C) {α:Type u} (s:Seq α) (n:Nat) : s.tail.drop n=s.drop (n+1) :=
  (dropAddPA c s 1 n).symm.trans (congrArg (s.drop) (addComm c 1 n))
theorem headDropPA (c:C) {α:Type u} (s:Seq α) (n:Nat) : (s.drop n).head=s.get? n :=
  (dropReadPA c s n 0).trans (congrArg (s.get?) (addZero c n))
theorem dropSuccConsPA (c:C) {α:Type u} (x:α) (s:Seq α) (n:Nat) : (Seq.cons x s).drop (n+1)=s.drop n :=
  (dropTailPA c (Seq.cons x s) n).symm
theorem dropNilPA (c:C) (α:Type u) (n:Nat) : (Seq.nil:Seq α).drop n=Seq.nil := by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [←dropTailPA c];exact ih
end Peanlib.SeqDrop

universe u
open Stream' Stream'.Seq Peanlib.SeqDrop

namespace Peanlib.ScopeListSum
theorem scopeExact_seq_drop_15797f18dbf522c6 : type_of% @Stream'.Seq.drop_get? := by
  intro α n m s
  exact dropReadPA Replay.exportedNegative s n m

theorem scopeExact_seq_drop_e79826d66ea40ee0 : type_of% @Stream'.Seq.dropn_add := by
  intro α s m n
  exact dropAddPA Replay.exportedNegative s m n

theorem scopeExact_seq_drop_8d7741bfbfc1eb09 : type_of% @Stream'.Seq.dropn_tail := by
  intro α s n
  exact dropTailPA Replay.exportedNegative s n

theorem scopeExact_seq_drop_35ba9c4947756e58 : type_of% @Stream'.Seq.head_dropn := by
  intro α s n
  exact headDropPA Replay.exportedNegative s n

theorem scopeExact_seq_drop_e01506af457a9266 : type_of% @Stream'.Seq.drop_succ_cons := by
  intro α x s n
  exact dropSuccConsPA Replay.exportedNegative x s n

theorem scopeExact_seq_drop_2fc09170563dd9e2 : type_of% @Stream'.Seq.drop_nil := by
  intro α n
  exact dropNilPA Replay.exportedNegative α n

end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.scopeExact_seq_drop_15797f18dbf522c6
#print axioms Peanlib.ScopeListSum.scopeExact_seq_drop_e79826d66ea40ee0
#print axioms Peanlib.ScopeListSum.scopeExact_seq_drop_8d7741bfbfc1eb09
#print axioms Peanlib.ScopeListSum.scopeExact_seq_drop_35ba9c4947756e58
#print axioms Peanlib.ScopeListSum.scopeExact_seq_drop_e01506af457a9266
#print axioms Peanlib.ScopeListSum.scopeExact_seq_drop_2fc09170563dd9e2

open Lean Meta Elab Command
set_option linter.unusedVariables false
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Stream'.Seq.drop_get?
  let proof := `Peanlib.ScopeListSum.scopeExact_seq_drop_15797f18dbf522c6
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_seq_drop_15797f18dbf522c6

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Stream'.Seq.dropn_add
  let proof := `Peanlib.ScopeListSum.scopeExact_seq_drop_e79826d66ea40ee0
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_seq_drop_e79826d66ea40ee0

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Stream'.Seq.dropn_tail
  let proof := `Peanlib.ScopeListSum.scopeExact_seq_drop_8d7741bfbfc1eb09
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_seq_drop_8d7741bfbfc1eb09

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Stream'.Seq.head_dropn
  let proof := `Peanlib.ScopeListSum.scopeExact_seq_drop_35ba9c4947756e58
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_seq_drop_35ba9c4947756e58

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Stream'.Seq.drop_succ_cons
  let proof := `Peanlib.ScopeListSum.scopeExact_seq_drop_e01506af457a9266
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_seq_drop_e01506af457a9266

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Stream'.Seq.drop_nil
  let proof := `Peanlib.ScopeListSum.scopeExact_seq_drop_2fc09170563dd9e2
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_seq_drop_2fc09170563dd9e2
