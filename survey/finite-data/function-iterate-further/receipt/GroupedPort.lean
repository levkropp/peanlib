import Lean.Util.CollectAxioms
import Mathlib.Logic.Function.Iterate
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
theorem itAdd (c:C) {α:Type u} (f:α→α) (m n:Nat) : f^[m+n]=f^[m] ∘ f^[n] := by
  induction n with
  | zero=>rw [addZero c]; rfl
  | succ n ih=>rw [addSucc c]; change f^[m+n] ∘ f=f^[m] ∘ (f^[n] ∘ f); rw [ih];rfl

theorem itAddApply (c:C) {α:Type u} (f:α→α) (m n:Nat) (x:α) : f^[m+n] x=f^[m] (f^[n] x) := congrFun (itAdd c f m n) x

theorem itMul (c:C) {α:Type u} (f:α→α) (m n:Nat) : f^[m*n]=f^[m]^[n] := by
  induction n with
  | zero=>rw [mulZero c];rfl
  | succ n ih=>rw [mulSucc c,itAdd c,ih];rfl

theorem itRight (c:C) {α:Type u} (f:α→α) (n:Nat) : f^[n.succ]=f ∘ f^[n] := by
  change f^[n+1]=f ∘ f^[n]
  rw [addComm c n 1,itAdd c];rfl

theorem itRightApply (c:C) {α:Type u} (f:α→α) (n:Nat) (x:α) : f^[n.succ] x=f (f^[n] x) := congrFun (itRight c f n) x

theorem itIndexComm (c:C) {α:Type u} (f:α→α) (m n:Nat) : f^[n]^[m]=f^[m]^[n] :=
  (itMul c f n m).symm.trans ((congrArg (Nat.iterate f) (mulComm c n m)).trans (itMul c f m n))

theorem itSameComm (c:C) {α:Type u} (f:α→α) (m n:Nat) : Function.Commute f^[m] f^[n] := fun x=>
  (itAddApply c f m n x).symm.trans ((congrArg (fun k=>f^[k] x) (addComm c m n)).trans (itAddApply c f n m x))

theorem itFixed (c:C) {α:Type u} {f:α→α} {x:α} (h:f x=x) (n:Nat) : f^[n] x=x := by
  induction n with
  | zero=>rfl
  | succ n ih=>exact (itRightApply c f n x).trans ((congrArg f ih).trans h)

theorem itInjective (c:C) {α:Type u} {f:α→α} (h:Function.Injective f) (n:Nat) : Function.Injective f^[n] := by
  induction n with
  | zero=>intro x y e;exact e
  | succ n ih=>intro x y e;rw [itRightApply c,itRightApply c] at e; exact ih (h e)

theorem itSurjective (c:C) {α:Type u} {f:α→α} (h:Function.Surjective f) (n:Nat) : Function.Surjective f^[n] := by
  induction n with
  | zero=>intro x;exact ⟨x,rfl⟩
  | succ n ih=>intro x;obtain ⟨y,e⟩:=h x;obtain ⟨z,k⟩:=ih y;exact ⟨z,(itRightApply c f n z).trans ((congrArg f k).trans e)⟩

theorem itLeftInverse (c:C) {α:Type u} {f g:α→α} (h:Function.LeftInverse g f) (n:Nat) : Function.LeftInverse g^[n] f^[n] := by
  induction n with
  | zero=>intro x;rfl
  | succ n ih=>intro x;change g^[n] (g (f^[n.succ] x))=x;rw [itRightApply c f,h];exact ih x

theorem itSemi (c:C) {α:Type u} {β:Type v} {f:α→β} {ga:α→α} {gb:β→β} (h:Function.Semiconj f ga gb) (n:Nat) : Function.Semiconj f ga^[n] gb^[n] := by
  induction n with
  | zero=>intro x;rfl
  | succ n ih=>intro x;rw [itRightApply c ga,itRightApply c gb,h,ih]

theorem itSemiLeft (c:C) {α:Type u} {f:α→α} {g:Nat→α→α} (h:∀ n,Function.Semiconj f (g n) (g (n+1))) (n k:Nat) : Function.Semiconj f^[n] (g k) (g (n+k)) := by
  induction n generalizing k with
  | zero=>intro x;rw [addComm c 0 k,addZero c];rfl
  | succ n ih=>intro x;change f^[n] (f (g k x))=g (n.succ+k) (f^[n] (f x));rw [h k,ih (k+1)];have e:n.succ+k=n+(k+1):=(addComm c n.succ k).trans ((addSucc c k n).trans ((congrArg Nat.succ (addComm c k n)).trans (addSucc c n k).symm));rw [e]

theorem itCommLeft (c:C) {α:Type u} {f g:α→α} (h:Function.Commute f g) (n:Nat) : Function.Commute f^[n] g := fun x=>(itSemi c (fun x=>(h x).symm : Function.Commute g f) n x).symm

theorem itCommBoth (c:C) {α:Type u} {f g:α→α} (h:Function.Commute f g) (m n:Nat) : Function.Commute f^[m] g^[n] := itSemi c (itCommLeft c h m) n

theorem itCommEq (c:C) {α:Type u} {f g:α→α} (h:Function.Commute f g) (n:Nat) {x:α} (hx:f x=g x) : f^[n] x=g^[n] x := by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [itRightApply c f,itRightApply c g,ih]; exact (itSemi c h n x).trans ((congrArg (g^[n]) hx).trans (itSameComm c g n 1 x))
end Peanlib.FunctionIterate

namespace Peanlib.FunctionIterate
open Function
universe u v w

theorem itId (c:C) {α:Type u} (n:Nat) : (id:α→α)^[n]=id := by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [itRight c,ih];rfl

theorem itInvariant (c:C) {α:Type u} {β:Type v} {f:α→α} {g:α→β} (h:g ∘ f=g) (n:Nat) : g ∘ f^[n]=g := by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [itRight c];change (g ∘ f) ∘ f^[n]=g;rw [h];exact ih

theorem itSemi2 (c:C) {α:Type u} {f:α→α} {op:α→α→α} (h:Function.Semiconj₂ f op op) (n:Nat) : Function.Semiconj₂ f^[n] op op := by
  induction n with
  | zero=>intro x y;rfl
  | succ n ih=>intro x y;rw [itRightApply c,itRightApply c f n x,itRightApply c f n y,ih,h]

theorem itAddEq (c:C) {α:Type u} {f:α→α} {m n:Nat} {a:α} (hf:Function.Injective f) : f^[m+n] a=f^[n] a ↔ f^[m] a=a := by
  rw [addComm c m n,itAddApply c]
  exact ⟨fun e=>itInjective c hf n e,fun h=>congrArg (f^[n]) h⟩

theorem itFoldl (c:C) {α:Type u} {β:Type v} (f:α→α) (a:α) (l:List β) : l.foldl (fun b _=>f b) a=f^[l.length] a := by
  induction l generalizing a with
  | nil=>rfl
  | cons b l ih=>change l.foldl (fun b _=>f b) (f a)=f^[l.length.succ] a;exact (ih (f a)).trans ((itSameComm c f l.length 1 a).trans (itRightApply c f l.length a).symm)

theorem itFoldr (c:C) {α:Type u} {β:Type v} (f:β→β) (a:β) (l:List α) : l.foldr (fun _=>f) a=f^[l.length] a := by
  induction l with
  | nil=>rfl
  | cons b l ih=>change f (l.foldr (fun _=>f) a)=f^[l.length.succ] a;exact (congrArg f ih).trans (itRightApply c f l.length a).symm

theorem itPi (c:C) {ι:Type u} {α:ι→Type v} (f:∀ i,α i→α i) (n:Nat) : (Pi.map f)^[n]=Pi.map (fun i=>(f i)^[n]) := by
  induction n with
  | zero=>rfl
  | succ n ih=>change (Pi.map f)^[n+1]=Pi.map (fun i=>(f i)^[n.succ]);rw [itAdd c,ih];rfl
end Peanlib.FunctionIterate

universe u v w
open Peanlib.FunctionIterate

namespace Peanlib.ScopeListSum
theorem scopeExact_function_iterate_further_4249d7f01cccc44a : type_of% @Function.iterate_id := by
  intro α n
  exact itId Replay.exportedNegative n

theorem scopeExact_function_iterate_further_a165d383063622be : type_of% @Function.iterate_invariant := by
  intro α β f g h n
  exact itInvariant Replay.exportedNegative h n

theorem scopeExact_function_iterate_further_02f6bac81eee6bd5 : type_of% @Function.Semiconj₂.iterate := by
  intro α f op h n
  exact itSemi2 Replay.exportedNegative h n

theorem scopeExact_function_iterate_further_7f4bd771b7e5e01a : type_of% @Function.iterate_add_eq_iterate := by
  intro α f m n a h
  exact itAddEq Replay.exportedNegative h

theorem scopeExact_function_iterate_further_c89cd8239225eb28 : type_of% @Function.iterate_cancel_of_add := by
  intro α f m n a h e
  exact (itAddEq Replay.exportedNegative h).mp e

theorem scopeExact_function_iterate_further_29fd0bf4a0cd14a6 : type_of% @List.foldl_const := by
  intro α β f a l
  exact itFoldl Replay.exportedNegative f a l

theorem scopeExact_function_iterate_further_3e5ae5e1aa8c066c : type_of% @List.foldr_const := by
  intro α β f a l
  exact itFoldr Replay.exportedNegative f a l

theorem scopeExact_function_iterate_further_10641b7db1a72ac9 : type_of% @Pi.map_iterate := by
  intro ι α f n
  exact itPi Replay.exportedNegative f n

end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.scopeExact_function_iterate_further_4249d7f01cccc44a
#print axioms Peanlib.ScopeListSum.scopeExact_function_iterate_further_a165d383063622be
#print axioms Peanlib.ScopeListSum.scopeExact_function_iterate_further_02f6bac81eee6bd5
#print axioms Peanlib.ScopeListSum.scopeExact_function_iterate_further_7f4bd771b7e5e01a
#print axioms Peanlib.ScopeListSum.scopeExact_function_iterate_further_c89cd8239225eb28
#print axioms Peanlib.ScopeListSum.scopeExact_function_iterate_further_29fd0bf4a0cd14a6
#print axioms Peanlib.ScopeListSum.scopeExact_function_iterate_further_3e5ae5e1aa8c066c
#print axioms Peanlib.ScopeListSum.scopeExact_function_iterate_further_10641b7db1a72ac9

open Lean Meta Elab Command
set_option linter.unusedVariables false
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Function.iterate_id
  let proof := `Peanlib.ScopeListSum.scopeExact_function_iterate_further_4249d7f01cccc44a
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
#print axioms Peanlib.ScopeListSum.scopeExact_function_iterate_further_4249d7f01cccc44a

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Function.iterate_invariant
  let proof := `Peanlib.ScopeListSum.scopeExact_function_iterate_further_a165d383063622be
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
#print axioms Peanlib.ScopeListSum.scopeExact_function_iterate_further_a165d383063622be

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Function.Semiconj₂.iterate
  let proof := `Peanlib.ScopeListSum.scopeExact_function_iterate_further_02f6bac81eee6bd5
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
#print axioms Peanlib.ScopeListSum.scopeExact_function_iterate_further_02f6bac81eee6bd5

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Function.iterate_add_eq_iterate
  let proof := `Peanlib.ScopeListSum.scopeExact_function_iterate_further_7f4bd771b7e5e01a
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
#print axioms Peanlib.ScopeListSum.scopeExact_function_iterate_further_7f4bd771b7e5e01a

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Function.iterate_cancel_of_add
  let proof := `Peanlib.ScopeListSum.scopeExact_function_iterate_further_c89cd8239225eb28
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
#print axioms Peanlib.ScopeListSum.scopeExact_function_iterate_further_c89cd8239225eb28

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.foldl_const
  let proof := `Peanlib.ScopeListSum.scopeExact_function_iterate_further_29fd0bf4a0cd14a6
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
#print axioms Peanlib.ScopeListSum.scopeExact_function_iterate_further_29fd0bf4a0cd14a6

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.foldr_const
  let proof := `Peanlib.ScopeListSum.scopeExact_function_iterate_further_3e5ae5e1aa8c066c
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
#print axioms Peanlib.ScopeListSum.scopeExact_function_iterate_further_3e5ae5e1aa8c066c

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Pi.map_iterate
  let proof := `Peanlib.ScopeListSum.scopeExact_function_iterate_further_10641b7db1a72ac9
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
#print axioms Peanlib.ScopeListSum.scopeExact_function_iterate_further_10641b7db1a72ac9
