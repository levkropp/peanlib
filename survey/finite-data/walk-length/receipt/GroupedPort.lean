import Lean.Util.CollectAxioms
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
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

namespace Peanlib.WalkLength
open SimpleGraph SimpleGraph.Walk Peanlib.FunctionIterate
universe u
abbrev Cert := type_of% Replay.exportedNegative
theorem addLeftStepPA (c:Cert) (a b:Nat) : a.succ+b=(a+b).succ :=
  (addComm c a.succ b).trans ((addSucc c b a).trans (congrArg Nat.succ (addComm c b a)))
theorem addLeftZeroPA (c:Cert) (a:Nat) : 0+a=a :=
  (addComm c 0 a).trans (addZero c a)
theorem walkAppendLengthPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v w:V} (p:G.Walk u v) (q:G.Walk v w) :
    (p.append q).length=p.length+q.length := by
  induction p with
  | nil=>exact (addLeftZeroPA c q.length).symm
  | cons h p ih=>
    change (p.append q).length.succ=p.length.succ+q.length
    exact (congrArg Nat.succ (ih q)).trans (addLeftStepPA c p.length q.length).symm
theorem walkReverseAuxLengthPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v w:V} (p:G.Walk u v) (q:G.Walk u w) :
    (p.reverseAux q).length=p.length+q.length := by
  induction p with
  | nil=>exact (addLeftZeroPA c q.length).symm
  | cons h p ih=>
    change (p.reverseAux (Walk.cons h.symm q)).length=p.length.succ+q.length
    exact (ih (Walk.cons h.symm q)).trans ((addSucc c p.length q.length).trans (addLeftStepPA c p.length q.length).symm)
theorem walkReverseLengthPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) :
    p.reverse.length=p.length :=
  (walkReverseAuxLengthPA c p Walk.nil).trans (addZero c p.length)
theorem walkSupportLengthPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) :
    p.support.length=p.length+1 := by
  induction p with
  | nil=>rfl
  | cons h p ih=>
    change p.support.length.succ=p.length.succ+1
    exact (congrArg Nat.succ ih).trans (addLeftStepPA c p.length 1).symm
theorem walkDartsLengthPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) :
    p.darts.length=p.length := by
  induction p with
  | nil=>rfl
  | cons h p ih=>
    change p.darts.length.succ=p.length.succ
    exact (addSucc c p.darts.length 0).symm.trans ((congrArg (fun n=>n+1) ih).trans (addSucc c p.length 0))
theorem listMapLengthPA (c:Cert) {α β:Type u} (f:α→β) (l:List α) : (l.map f).length=l.length := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    exact (addSucc c (l.map f).length 0).symm.trans ((congrArg (fun n=>n+1) ih).trans (addSucc c l.length 0))
theorem walkEdgesLengthPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) :
    p.edges.length=p.length :=
  (listMapLengthPA c SimpleGraph.Dart.edge p.darts).trans (walkDartsLengthPA c p)
end Peanlib.WalkLength

universe u
open SimpleGraph SimpleGraph.Walk Peanlib.WalkLength

namespace Peanlib.ScopeListSum
theorem scopeExact_walk_len_7f0aa21d14706078 : type_of% @SimpleGraph.Walk.length_append := by
  intro V G a b z p q
  exact walkAppendLengthPA Replay.exportedNegative p q

theorem scopeExact_walk_len_ad5a4c04681cde0f : type_of% @SimpleGraph.Walk.length_concat := by
  intro V G a b z p h
  exact walkAppendLengthPA Replay.exportedNegative p (Walk.cons h Walk.nil)

theorem scopeExact_walk_len_2a3319d33f0d44b7 : type_of% @SimpleGraph.Walk.length_reverseAux := by
  intro V G a b z p q
  exact walkReverseAuxLengthPA Replay.exportedNegative p q

theorem scopeExact_walk_len_ee2d5aab7c886d88 : type_of% @SimpleGraph.Walk.length_reverse := by
  intro V G a b p
  exact walkReverseLengthPA Replay.exportedNegative p

theorem scopeExact_walk_len_446f324a00d52dee : type_of% @SimpleGraph.Walk.length_support := by
  intro V G a b p
  exact walkSupportLengthPA Replay.exportedNegative p

theorem scopeExact_walk_len_4bbbb82a9db5f60d : type_of% @SimpleGraph.Walk.length_darts := by
  intro V G a b p
  exact walkDartsLengthPA Replay.exportedNegative p

theorem scopeExact_walk_len_142fad6d32ea9229 : type_of% @SimpleGraph.Walk.length_edges := by
  intro V G a b p
  exact walkEdgesLengthPA Replay.exportedNegative p

end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.scopeExact_walk_len_7f0aa21d14706078
#print axioms Peanlib.ScopeListSum.scopeExact_walk_len_ad5a4c04681cde0f
#print axioms Peanlib.ScopeListSum.scopeExact_walk_len_2a3319d33f0d44b7
#print axioms Peanlib.ScopeListSum.scopeExact_walk_len_ee2d5aab7c886d88
#print axioms Peanlib.ScopeListSum.scopeExact_walk_len_446f324a00d52dee
#print axioms Peanlib.ScopeListSum.scopeExact_walk_len_4bbbb82a9db5f60d
#print axioms Peanlib.ScopeListSum.scopeExact_walk_len_142fad6d32ea9229

open Lean Meta Elab Command
set_option linter.unusedVariables false
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `SimpleGraph.Walk.length_append
  let proof := `Peanlib.ScopeListSum.scopeExact_walk_len_7f0aa21d14706078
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
#print axioms Peanlib.ScopeListSum.scopeExact_walk_len_7f0aa21d14706078

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `SimpleGraph.Walk.length_concat
  let proof := `Peanlib.ScopeListSum.scopeExact_walk_len_ad5a4c04681cde0f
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
#print axioms Peanlib.ScopeListSum.scopeExact_walk_len_ad5a4c04681cde0f

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `SimpleGraph.Walk.length_reverseAux
  let proof := `Peanlib.ScopeListSum.scopeExact_walk_len_2a3319d33f0d44b7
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
#print axioms Peanlib.ScopeListSum.scopeExact_walk_len_2a3319d33f0d44b7

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `SimpleGraph.Walk.length_reverse
  let proof := `Peanlib.ScopeListSum.scopeExact_walk_len_ee2d5aab7c886d88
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
#print axioms Peanlib.ScopeListSum.scopeExact_walk_len_ee2d5aab7c886d88

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `SimpleGraph.Walk.length_support
  let proof := `Peanlib.ScopeListSum.scopeExact_walk_len_446f324a00d52dee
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
#print axioms Peanlib.ScopeListSum.scopeExact_walk_len_446f324a00d52dee

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `SimpleGraph.Walk.length_darts
  let proof := `Peanlib.ScopeListSum.scopeExact_walk_len_4bbbb82a9db5f60d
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
#print axioms Peanlib.ScopeListSum.scopeExact_walk_len_4bbbb82a9db5f60d

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `SimpleGraph.Walk.length_edges
  let proof := `Peanlib.ScopeListSum.scopeExact_walk_len_142fad6d32ea9229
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
#print axioms Peanlib.ScopeListSum.scopeExact_walk_len_142fad6d32ea9229
