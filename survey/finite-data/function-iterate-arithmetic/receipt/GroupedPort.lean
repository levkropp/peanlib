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

universe u v w
open Peanlib.FunctionIterate

namespace Peanlib.ScopeListSum
theorem scopeExact_function_iterate_3fdd5e02fb97225f : type_of% @Function.iterate_add := by
  intro α f m n
  exact itAdd Replay.exportedNegative f m n

theorem scopeExact_function_iterate_6638766ebd39a5b1 : type_of% @Function.iterate_add_apply := by
  intro α f m n x
  exact itAddApply Replay.exportedNegative f m n x

theorem scopeExact_function_iterate_101b923154dd9ec0 : type_of% @Function.iterate_mul := by
  intro α f m n
  exact itMul Replay.exportedNegative f m n

theorem scopeExact_function_iterate_ee4747444553f20b : type_of% @Function.iterate_succ' := by
  intro α f n
  exact itRight Replay.exportedNegative f n

theorem scopeExact_function_iterate_18045081c96197f4 : type_of% @Function.iterate_succ_apply' := by
  intro α f n x
  exact itRightApply Replay.exportedNegative f n x

theorem scopeExact_function_iterate_e1ba4e46f83abd54 : type_of% @Function.iterate_comm := by
  intro α f m n
  exact itIndexComm Replay.exportedNegative f m n

theorem scopeExact_function_iterate_41e5720b9813f184 : type_of% @Function.iterate_commute := by
  intro α m n f
  exact itIndexComm Replay.exportedNegative f m n

theorem scopeExact_function_iterate_7474b7320197b01f : type_of% @Function.Commute.iterate_self := by
  intro α f n
  exact itSameComm Replay.exportedNegative f n 1

theorem scopeExact_function_iterate_df6b5850ab2a4775 : type_of% @Function.Commute.self_iterate := by
  intro α f n
  exact itSameComm Replay.exportedNegative f 1 n

theorem scopeExact_function_iterate_3d3be57186be7f95 : type_of% @Function.Commute.iterate_iterate_self := by
  intro α f m n
  exact itSameComm Replay.exportedNegative f m n

theorem scopeExact_function_iterate_e24f2effc1876f32 : type_of% @Function.iterate_fixed := by
  intro α f x h n
  exact itFixed Replay.exportedNegative h n

theorem scopeExact_function_iterate_714664ed0b94cdde : type_of% @Function.Injective.iterate := by
  intro α f h n
  exact itInjective Replay.exportedNegative h n

theorem scopeExact_function_iterate_7d116126d82f911f : type_of% @Function.Surjective.iterate := by
  intro α f h n
  exact itSurjective Replay.exportedNegative h n

theorem scopeExact_function_iterate_da543f887f838e53 : type_of% @Function.Bijective.iterate := by
  intro α f h n
  exact ⟨itInjective Replay.exportedNegative h.1 n,itSurjective Replay.exportedNegative h.2 n⟩

theorem scopeExact_function_iterate_a19644ffa4d1b6c9 : type_of% @Function.LeftInverse.iterate := by
  intro α f g h n
  exact itLeftInverse Replay.exportedNegative h n

theorem scopeExact_function_iterate_de8f7910d9b27195 : type_of% @Function.RightInverse.iterate := by
  intro α f g h n
  exact itLeftInverse Replay.exportedNegative h n

theorem scopeExact_function_iterate_7bd6fbf97ee5240a : type_of% @Function.Semiconj.iterate_right := by
  intro α β f ga gb h n
  exact itSemi Replay.exportedNegative h n

theorem scopeExact_function_iterate_0e20f4e6fdea7932 : type_of% @Function.Semiconj.iterate_left := by
  intro α f g h n k
  exact itSemiLeft Replay.exportedNegative h n k

theorem scopeExact_function_iterate_6d3ec7b7241098c0 : type_of% @Function.Commute.iterate_right := by
  intro α f g h n
  exact itSemi Replay.exportedNegative h n

theorem scopeExact_function_iterate_fe8cc1029f243a79 : type_of% @Function.Commute.iterate_left := by
  intro α f g h n
  exact itCommLeft Replay.exportedNegative h n

theorem scopeExact_function_iterate_6251def383a34fef : type_of% @Function.Commute.iterate_iterate := by
  intro α f g h m n
  exact itCommBoth Replay.exportedNegative h m n

theorem scopeExact_function_iterate_86523f31a4e3771a : type_of% @Function.Commute.iterate_eq_of_map_eq := by
  intro α f g h n x hx
  exact itCommEq Replay.exportedNegative h n hx

end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.scopeExact_function_iterate_3fdd5e02fb97225f
#print axioms Peanlib.ScopeListSum.scopeExact_function_iterate_6638766ebd39a5b1
#print axioms Peanlib.ScopeListSum.scopeExact_function_iterate_101b923154dd9ec0
#print axioms Peanlib.ScopeListSum.scopeExact_function_iterate_ee4747444553f20b
#print axioms Peanlib.ScopeListSum.scopeExact_function_iterate_18045081c96197f4
#print axioms Peanlib.ScopeListSum.scopeExact_function_iterate_e1ba4e46f83abd54
#print axioms Peanlib.ScopeListSum.scopeExact_function_iterate_41e5720b9813f184
#print axioms Peanlib.ScopeListSum.scopeExact_function_iterate_7474b7320197b01f
#print axioms Peanlib.ScopeListSum.scopeExact_function_iterate_df6b5850ab2a4775
#print axioms Peanlib.ScopeListSum.scopeExact_function_iterate_3d3be57186be7f95
#print axioms Peanlib.ScopeListSum.scopeExact_function_iterate_e24f2effc1876f32
#print axioms Peanlib.ScopeListSum.scopeExact_function_iterate_714664ed0b94cdde
#print axioms Peanlib.ScopeListSum.scopeExact_function_iterate_7d116126d82f911f
#print axioms Peanlib.ScopeListSum.scopeExact_function_iterate_da543f887f838e53
#print axioms Peanlib.ScopeListSum.scopeExact_function_iterate_a19644ffa4d1b6c9
#print axioms Peanlib.ScopeListSum.scopeExact_function_iterate_de8f7910d9b27195
#print axioms Peanlib.ScopeListSum.scopeExact_function_iterate_7bd6fbf97ee5240a
#print axioms Peanlib.ScopeListSum.scopeExact_function_iterate_0e20f4e6fdea7932
#print axioms Peanlib.ScopeListSum.scopeExact_function_iterate_6d3ec7b7241098c0
#print axioms Peanlib.ScopeListSum.scopeExact_function_iterate_fe8cc1029f243a79
#print axioms Peanlib.ScopeListSum.scopeExact_function_iterate_6251def383a34fef
#print axioms Peanlib.ScopeListSum.scopeExact_function_iterate_86523f31a4e3771a

open Lean Meta Elab Command
set_option linter.unusedVariables false
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Function.iterate_add
  let proof := `Peanlib.ScopeListSum.scopeExact_function_iterate_3fdd5e02fb97225f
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
#print axioms Peanlib.ScopeListSum.scopeExact_function_iterate_3fdd5e02fb97225f

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Function.iterate_add_apply
  let proof := `Peanlib.ScopeListSum.scopeExact_function_iterate_6638766ebd39a5b1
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
#print axioms Peanlib.ScopeListSum.scopeExact_function_iterate_6638766ebd39a5b1

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Function.iterate_mul
  let proof := `Peanlib.ScopeListSum.scopeExact_function_iterate_101b923154dd9ec0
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
#print axioms Peanlib.ScopeListSum.scopeExact_function_iterate_101b923154dd9ec0

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Function.iterate_succ'
  let proof := `Peanlib.ScopeListSum.scopeExact_function_iterate_ee4747444553f20b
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
#print axioms Peanlib.ScopeListSum.scopeExact_function_iterate_ee4747444553f20b

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Function.iterate_succ_apply'
  let proof := `Peanlib.ScopeListSum.scopeExact_function_iterate_18045081c96197f4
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
#print axioms Peanlib.ScopeListSum.scopeExact_function_iterate_18045081c96197f4

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Function.iterate_comm
  let proof := `Peanlib.ScopeListSum.scopeExact_function_iterate_e1ba4e46f83abd54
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
#print axioms Peanlib.ScopeListSum.scopeExact_function_iterate_e1ba4e46f83abd54

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Function.iterate_commute
  let proof := `Peanlib.ScopeListSum.scopeExact_function_iterate_41e5720b9813f184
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
#print axioms Peanlib.ScopeListSum.scopeExact_function_iterate_41e5720b9813f184

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Function.Commute.iterate_self
  let proof := `Peanlib.ScopeListSum.scopeExact_function_iterate_7474b7320197b01f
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
#print axioms Peanlib.ScopeListSum.scopeExact_function_iterate_7474b7320197b01f

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Function.Commute.self_iterate
  let proof := `Peanlib.ScopeListSum.scopeExact_function_iterate_df6b5850ab2a4775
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
#print axioms Peanlib.ScopeListSum.scopeExact_function_iterate_df6b5850ab2a4775

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Function.Commute.iterate_iterate_self
  let proof := `Peanlib.ScopeListSum.scopeExact_function_iterate_3d3be57186be7f95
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
#print axioms Peanlib.ScopeListSum.scopeExact_function_iterate_3d3be57186be7f95

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Function.iterate_fixed
  let proof := `Peanlib.ScopeListSum.scopeExact_function_iterate_e24f2effc1876f32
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
#print axioms Peanlib.ScopeListSum.scopeExact_function_iterate_e24f2effc1876f32

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Function.Injective.iterate
  let proof := `Peanlib.ScopeListSum.scopeExact_function_iterate_714664ed0b94cdde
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
#print axioms Peanlib.ScopeListSum.scopeExact_function_iterate_714664ed0b94cdde

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Function.Surjective.iterate
  let proof := `Peanlib.ScopeListSum.scopeExact_function_iterate_7d116126d82f911f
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
#print axioms Peanlib.ScopeListSum.scopeExact_function_iterate_7d116126d82f911f

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Function.Bijective.iterate
  let proof := `Peanlib.ScopeListSum.scopeExact_function_iterate_da543f887f838e53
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
#print axioms Peanlib.ScopeListSum.scopeExact_function_iterate_da543f887f838e53

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Function.LeftInverse.iterate
  let proof := `Peanlib.ScopeListSum.scopeExact_function_iterate_a19644ffa4d1b6c9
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
#print axioms Peanlib.ScopeListSum.scopeExact_function_iterate_a19644ffa4d1b6c9

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Function.RightInverse.iterate
  let proof := `Peanlib.ScopeListSum.scopeExact_function_iterate_de8f7910d9b27195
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
#print axioms Peanlib.ScopeListSum.scopeExact_function_iterate_de8f7910d9b27195

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Function.Semiconj.iterate_right
  let proof := `Peanlib.ScopeListSum.scopeExact_function_iterate_7bd6fbf97ee5240a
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
#print axioms Peanlib.ScopeListSum.scopeExact_function_iterate_7bd6fbf97ee5240a

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Function.Semiconj.iterate_left
  let proof := `Peanlib.ScopeListSum.scopeExact_function_iterate_0e20f4e6fdea7932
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
#print axioms Peanlib.ScopeListSum.scopeExact_function_iterate_0e20f4e6fdea7932

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Function.Commute.iterate_right
  let proof := `Peanlib.ScopeListSum.scopeExact_function_iterate_6d3ec7b7241098c0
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
#print axioms Peanlib.ScopeListSum.scopeExact_function_iterate_6d3ec7b7241098c0

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Function.Commute.iterate_left
  let proof := `Peanlib.ScopeListSum.scopeExact_function_iterate_fe8cc1029f243a79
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
#print axioms Peanlib.ScopeListSum.scopeExact_function_iterate_fe8cc1029f243a79

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Function.Commute.iterate_iterate
  let proof := `Peanlib.ScopeListSum.scopeExact_function_iterate_6251def383a34fef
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
#print axioms Peanlib.ScopeListSum.scopeExact_function_iterate_6251def383a34fef

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Function.Commute.iterate_eq_of_map_eq
  let proof := `Peanlib.ScopeListSum.scopeExact_function_iterate_86523f31a4e3771a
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
#print axioms Peanlib.ScopeListSum.scopeExact_function_iterate_86523f31a4e3771a
