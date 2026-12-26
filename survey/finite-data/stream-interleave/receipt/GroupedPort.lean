import Lean.Util.CollectAxioms
import Mathlib.Data.Stream.Init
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

namespace Peanlib.StreamInterleave
open Stream' Peanlib.FunctionIterate
universe u
theorem iterShiftCF {α:Type u} (g:α → α) (x:α) (n:Nat) : Stream'.iterate g x (n+1)=Stream'.iterate g (g x) n := by
  induction n with
  | zero=>rfl
  | succ n ih=>exact congrArg g ih
def interStep {α:Type u} (p:Stream' α×Stream' α) := (p.2,p.1.tail)
theorem interShiftCF {α:Type u} (s t:Stream' α) (n:Nat) : (s⋈t).get (n+1)=(t⋈s.tail).get n :=
  congrArg (fun p:Stream' α×Stream' α=>p.1.head) (iterShiftCF interStep (s,t) n)
theorem interLeftPA (c:C) {α:Type u} (n:Nat) (s t:Stream' α) : (s⋈t).get (2*n)=s.get n := by
  induction n generalizing s t with
  | zero=>rfl
  | succ n ih=>
    rw [mulSucc c 2 n]
    exact (interShiftCF s t (2*n+1)).trans ((interShiftCF t s.tail (2*n)).trans (ih s.tail t.tail))
theorem interRightPA (c:C) {α:Type u} (n:Nat) (s t:Stream' α) : (s⋈t).get (2*n+1)=t.get n :=
  (interShiftCF s t (2*n)).trans (interLeftPA c n t s.tail)
theorem evenShiftCF {α:Type u} (s:Stream' α) (n:Nat) : s.even.get (n+1)=s.tail.tail.even.get n :=
  congrArg Stream'.head (iterShiftCF (fun s:Stream' α=>s.tail.tail) s n)
theorem evenReadPA (c:C) {α:Type u} (n:Nat) (s:Stream' α) : s.even.get n=s.get (2*n) := by
  induction n generalizing s with
  | zero=>rfl
  | succ n ih=>
    rw [mulSucc c 2 n]
    exact (evenShiftCF s n).trans (ih s.tail.tail)
theorem oddReadPA (c:C) {α:Type u} (n:Nat) (s:Stream' α) : s.odd.get n=s.get (2*n+1) := evenReadPA c n s.tail
theorem interMemLeftPA (c:C) {α:Type u} {a:α} (s t:Stream' α) (h:a∈s) : a∈s⋈t := by
  obtain ⟨n,e⟩:=h
  exact ⟨2*n,e.trans (interLeftPA c n s t).symm⟩
theorem interMemRightPA (c:C) {α:Type u} {a:α} (s t:Stream' α) (h:a∈t) : a∈s⋈t := by
  obtain ⟨n,e⟩:=h
  exact ⟨2*n+1,e.trans (interRightPA c n s t).symm⟩
theorem evenMemPA (c:C) {α:Type u} (a:α) (s:Stream' α) (h:a∈s.even) : a∈s := by
  obtain ⟨n,e⟩:=h
  exact ⟨2*n,e.trans (evenReadPA c n s)⟩
theorem oddMemPA (c:C) {α:Type u} (a:α) (s:Stream' α) (h:a∈s.odd) : a∈s := by
  obtain ⟨n,e⟩:=h
  exact ⟨2*n+1,e.trans (oddReadPA c n s)⟩
theorem streamDropReadPA (c:C) {α:Type u} (n m:Nat) (s:Stream' α) : (s.drop m).get n=s.get (m+n) := congrArg s (addComm c n m)
end Peanlib.StreamInterleave

universe u
open Stream' Peanlib.StreamInterleave

namespace Peanlib.ScopeListSum
theorem scopeExact_stream_inter_9cba1549c523c82e : type_of% @Stream'.get_interleave_left := by
  intro α n s t
  exact interLeftPA Replay.exportedNegative n s t

theorem scopeExact_stream_inter_3d010a2ea6ad16df : type_of% @Stream'.get_interleave_right := by
  intro α n s t
  exact interRightPA Replay.exportedNegative n s t

theorem scopeExact_stream_inter_e498f95826340168 : type_of% @Stream'.get_even := by
  intro α n s
  exact evenReadPA Replay.exportedNegative n s

theorem scopeExact_stream_inter_1aecfadd6a461219 : type_of% @Stream'.get_odd := by
  intro α n s
  exact oddReadPA Replay.exportedNegative n s

theorem scopeExact_stream_inter_7af21c5a8e523656 : type_of% @Stream'.mem_interleave_left := by
  intro α a s t h
  exact interMemLeftPA Replay.exportedNegative s t h

theorem scopeExact_stream_inter_14dcba707ebeaa4a : type_of% @Stream'.mem_interleave_right := by
  intro α a s t h
  exact interMemRightPA Replay.exportedNegative s t h

theorem scopeExact_stream_inter_5490d3bbea33aaa4 : type_of% @Stream'.mem_of_mem_even := by
  intro α a s h
  exact evenMemPA Replay.exportedNegative a s h

theorem scopeExact_stream_inter_57f2c66d947224a2 : type_of% @Stream'.mem_of_mem_odd := by
  intro α a s h
  exact oddMemPA Replay.exportedNegative a s h

theorem scopeExact_stream_inter_0e4ccce2f2bd99e1 : type_of% @Stream'.get_drop := by
  intro α n m s
  exact streamDropReadPA Replay.exportedNegative n m s

end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.scopeExact_stream_inter_9cba1549c523c82e
#print axioms Peanlib.ScopeListSum.scopeExact_stream_inter_3d010a2ea6ad16df
#print axioms Peanlib.ScopeListSum.scopeExact_stream_inter_e498f95826340168
#print axioms Peanlib.ScopeListSum.scopeExact_stream_inter_1aecfadd6a461219
#print axioms Peanlib.ScopeListSum.scopeExact_stream_inter_7af21c5a8e523656
#print axioms Peanlib.ScopeListSum.scopeExact_stream_inter_14dcba707ebeaa4a
#print axioms Peanlib.ScopeListSum.scopeExact_stream_inter_5490d3bbea33aaa4
#print axioms Peanlib.ScopeListSum.scopeExact_stream_inter_57f2c66d947224a2
#print axioms Peanlib.ScopeListSum.scopeExact_stream_inter_0e4ccce2f2bd99e1

open Lean Meta Elab Command
set_option linter.unusedVariables false
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Stream'.get_interleave_left
  let proof := `Peanlib.ScopeListSum.scopeExact_stream_inter_9cba1549c523c82e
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
#print axioms Peanlib.ScopeListSum.scopeExact_stream_inter_9cba1549c523c82e

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Stream'.get_interleave_right
  let proof := `Peanlib.ScopeListSum.scopeExact_stream_inter_3d010a2ea6ad16df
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
#print axioms Peanlib.ScopeListSum.scopeExact_stream_inter_3d010a2ea6ad16df

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Stream'.get_even
  let proof := `Peanlib.ScopeListSum.scopeExact_stream_inter_e498f95826340168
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
#print axioms Peanlib.ScopeListSum.scopeExact_stream_inter_e498f95826340168

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Stream'.get_odd
  let proof := `Peanlib.ScopeListSum.scopeExact_stream_inter_1aecfadd6a461219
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
#print axioms Peanlib.ScopeListSum.scopeExact_stream_inter_1aecfadd6a461219

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Stream'.mem_interleave_left
  let proof := `Peanlib.ScopeListSum.scopeExact_stream_inter_7af21c5a8e523656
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
#print axioms Peanlib.ScopeListSum.scopeExact_stream_inter_7af21c5a8e523656

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Stream'.mem_interleave_right
  let proof := `Peanlib.ScopeListSum.scopeExact_stream_inter_14dcba707ebeaa4a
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
#print axioms Peanlib.ScopeListSum.scopeExact_stream_inter_14dcba707ebeaa4a

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Stream'.mem_of_mem_even
  let proof := `Peanlib.ScopeListSum.scopeExact_stream_inter_5490d3bbea33aaa4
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
#print axioms Peanlib.ScopeListSum.scopeExact_stream_inter_5490d3bbea33aaa4

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Stream'.mem_of_mem_odd
  let proof := `Peanlib.ScopeListSum.scopeExact_stream_inter_57f2c66d947224a2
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
#print axioms Peanlib.ScopeListSum.scopeExact_stream_inter_57f2c66d947224a2

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Stream'.get_drop
  let proof := `Peanlib.ScopeListSum.scopeExact_stream_inter_0e4ccce2f2bd99e1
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
#print axioms Peanlib.ScopeListSum.scopeExact_stream_inter_0e4ccce2f2bd99e1
