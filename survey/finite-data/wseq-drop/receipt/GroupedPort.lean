import Lean.Util.CollectAxioms
import Mathlib.Data.WSeq.Basic
import Replay
set_option linter.unnecessarySeqFocus false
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

namespace Peanlib.ComputationBindCore
open Computation
universe u v
def emit {α:Type u} {β:Type v} (f:β → α⊕β) (o:α⊕β) := (Computation.Corec.f f o).1
def advance {α:Type u} {β:Type v} (f:β → α⊕β) (o:α⊕β) := (Computation.Corec.f f o).2
def trace {α:Type u} {β:Type v} (f:β → α⊕β) (o:α⊕β) (n:Nat) := emit f (Stream'.iterate (advance f) o n)
theorem iterShiftCF {α:Type u} (g:α → α) (x:α) (n:Nat) : Stream'.iterate g x (n+1)=Stream'.iterate g (g x) n := by
  induction n with
  | zero=>rfl
  | succ n ih=>exact congrArg g ih
theorem traceShiftCF {α:Type u} {β:Type v} (f:β → α⊕β) (o:α⊕β) (n:Nat) :
    trace f o (n+1)=trace f (advance f o) n := congrArg (emit f) (iterShiftCF (advance f) o n)
theorem nextStableCF {α:Type u} {β:Type v} (f:β → α⊕β) (o:α⊕β) {a:α} (h:emit f o=some a) : emit f (advance f o)=some a := by
  cases o with
  | inl x=>exact h
  | inr b=>
    cases e:f b with
    | inl x=>
      have hx:some x=some a:=by simpa only [emit,Computation.Corec.f,e] using h
      have he:advance f (Sum.inr b)=Sum.inl x:=e
      rw [he]
      exact hx
    | inr t=>
      have hx:none=some a:=by simpa only [emit,Computation.Corec.f,e] using h
      nomatch hx
theorem traceStableCF {α:Type u} {β:Type v} (f:β → α⊕β) (o:α⊕β) (n:Nat) {a:α}
    (h:trace f o n=some a) : trace f o (n+1)=some a :=
  nextStableCF f (Stream'.iterate (advance f) o n) h
def corecCF {α:Type u} {β:Type v} (f:β → α⊕β) (b:β) : Computation α :=
  ⟨Stream'.corec' (Computation.Corec.f f) (Sum.inr b),fun n _a h=>traceStableCF f (Sum.inr b) n h⟩
end Peanlib.ComputationBindCore

namespace Peanlib.WSeqClean
open Stream' Stream'.WSeq Peanlib.ComputationBindCore
universe u v
def seqEmit {α:Type u} {β:Type v} (f:β → Option (α×β)) (o:Option β) := (Seq.Corec.f f o).1
def seqAdvance {α:Type u} {β:Type v} (f:β → Option (α×β)) (o:Option β) := (Seq.Corec.f f o).2
theorem seqNextStableCF {α:Type u} {β:Type v} (f:β → Option (α×β)) (o:Option β)
    (h:seqEmit f o=none) : seqEmit f (seqAdvance f o)=none := by
  cases o with
  | none=>rfl
  | some b=>
    cases e:f b with
    | none=>
      have he:seqAdvance f (some b)=none:=by simp only [seqAdvance,Seq.Corec.f,e,-eq_self] <;> rfl
      rw [he];rfl
    | some p=>
      obtain ⟨a,b'⟩:=p
      have he:some a=none:=by simpa only [seqEmit,Seq.Corec.f,e] using h
      nomatch he
def seqCorecCF {α:Type u} {β:Type v} (f:β → Option (α×β)) (b:β) : Seq α :=
  ⟨Stream'.corec' (Seq.Corec.f f) (some b),fun {n} h=>seqNextStableCF f (Stream'.iterate (seqAdvance f) (some b) n) h⟩
def destructStep {α:Type u} (s:WSeq α) : Option (α×WSeq α)⊕WSeq α :=
  match Seq.destruct s with
  | none=>Sum.inl none
  | some (none,s')=>Sum.inr s'
  | some (some a,s')=>Sum.inl (some (a,s'))
def destructCF {α:Type u} (s:WSeq α) : Computation (Option (α×WSeq α)) :=
  Peanlib.ComputationBindCore.corecCF destructStep s
def headCF {α:Type u} (s:WSeq α) : Computation (Option α) := Computation.map (fun o=>Option.map Prod.fst o) (destructCF s)
def flattenStep {α:Type u} (c:Computation (WSeq α)) : Option (Option α×Computation (WSeq α)) :=
  match Computation.destruct c with
  | Sum.inl s=>Seq.omap Computation.pure (Seq.destruct s)
  | Sum.inr c'=>some (none,c')
def flattenCF {α:Type u} (c:Computation (WSeq α)) : WSeq α := seqCorecCF flattenStep c
def tailCF {α:Type u} (s:WSeq α) : WSeq α :=
  flattenCF (Computation.map (fun o=>Option.recOn o WSeq.nil Prod.snd) (destructCF s))
def dropCF {α:Type u} (s:WSeq α) : Nat → WSeq α
  | 0=>s
  | n+1=>tailCF (dropCF s n)
def getCF {α:Type u} (s:WSeq α) (n:Nat) : Computation (Option α) := headCF (dropCF s n)
end Peanlib.WSeqClean

namespace Peanlib.WSeqDrop
open Stream' Stream'.WSeq Peanlib.WSeqClean Peanlib.FunctionIterate
universe u
theorem dropAddPA (c:C) {α:Type u} (s:WSeq α) (m n:Nat) : dropCF s (m+n)=dropCF (dropCF s m) n := by
  induction n with
  | zero=>rw [addZero c];rfl
  | succ n ih=>rw [addSucc c];exact congrArg tailCF ih
theorem dropTailPA (c:C) {α:Type u} (s:WSeq α) (n:Nat) : dropCF (tailCF s) n=dropCF s (n+1) :=
  (dropAddPA c s 1 n).symm.trans (congrArg (dropCF s) (addComm c 1 n))
theorem getAddPA (c:C) {α:Type u} (s:WSeq α) (m n:Nat) : getCF s (m+n)=getCF (dropCF s m) n :=
  congrArg headCF (dropAddPA c s m n)
theorem getTailPA (c:C) {α:Type u} (s:WSeq α) (n:Nat) : getCF (tailCF s) n=getCF s (n+1) :=
  congrArg headCF (dropTailPA c s n)
end Peanlib.WSeqDrop

universe u
open Stream' Stream'.WSeq Peanlib.WSeqClean Peanlib.WSeqDrop

namespace Peanlib.ScopeListSum
theorem scopeExact_wseq_drop_90094ff171944440 : ∀ {α:Type u} (s:WSeq α) (m n:Nat),dropCF s (m+n)=dropCF (dropCF s m) n := by
  intro α s m n
  exact dropAddPA Replay.exportedNegative s m n

theorem scopeExact_wseq_drop_76e3ae8f1574fe96 : ∀ {α:Type u} (s:WSeq α) (n:Nat),dropCF (tailCF s) n=dropCF s (n+1) := by
  intro α s n
  exact dropTailPA Replay.exportedNegative s n

theorem scopeExact_wseq_drop_b2b05103ffc933fe : ∀ {α:Type u} (s:WSeq α) (m n:Nat),getCF s (m+n)=getCF (dropCF s m) n := by
  intro α s m n
  exact getAddPA Replay.exportedNegative s m n

theorem scopeExact_wseq_drop_111fa659fdbb2535 : ∀ {α:Type u} (s:WSeq α) (n:Nat),getCF (tailCF s) n=getCF s (n+1) := by
  intro α s n
  exact getTailPA Replay.exportedNegative s n

end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.scopeExact_wseq_drop_90094ff171944440
#print axioms Peanlib.ScopeListSum.scopeExact_wseq_drop_76e3ae8f1574fe96
#print axioms Peanlib.ScopeListSum.scopeExact_wseq_drop_b2b05103ffc933fe
#print axioms Peanlib.ScopeListSum.scopeExact_wseq_drop_111fa659fdbb2535

open Lean Meta Elab Command
set_option linter.unusedVariables false
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Stream'.WSeq.dropn_add
  let proof := `Peanlib.ScopeListSum.scopeExact_wseq_drop_90094ff171944440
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
#print axioms Peanlib.ScopeListSum.scopeExact_wseq_drop_90094ff171944440

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Stream'.WSeq.dropn_tail
  let proof := `Peanlib.ScopeListSum.scopeExact_wseq_drop_76e3ae8f1574fe96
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
#print axioms Peanlib.ScopeListSum.scopeExact_wseq_drop_76e3ae8f1574fe96

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Stream'.WSeq.get?_add
  let proof := `Peanlib.ScopeListSum.scopeExact_wseq_drop_b2b05103ffc933fe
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
#print axioms Peanlib.ScopeListSum.scopeExact_wseq_drop_b2b05103ffc933fe

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Stream'.WSeq.get?_tail
  let proof := `Peanlib.ScopeListSum.scopeExact_wseq_drop_111fa659fdbb2535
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
#print axioms Peanlib.ScopeListSum.scopeExact_wseq_drop_111fa659fdbb2535
