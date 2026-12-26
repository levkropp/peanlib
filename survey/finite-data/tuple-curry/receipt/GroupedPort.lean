import Lean.Util.CollectAxioms
import Mathlib.Data.Fin.Tuple.Curry
import Replay
set_option linter.unusedVariables false
namespace Peanlib.ScopeListSum
universe u
abbrev NEx (P : Nat → Prop) := (∀ x, P x → False) → False

abbrev NLe (x y : Nat) := NEx (fun k => x+k=y)

abbrev NLt (x y : Nat) := NLe x.succ y

theorem nLeIff (x y : Nat) : NLe x y ↔ x≤y := by
  constructor
  · intro h
    exact Decidable.byContradiction (fun no => h (fun _ e => no (Nat.le.intro e)))
  · intro h no
    let ⟨k,e⟩ := Nat.le.dest h
    exact no k e

theorem nLtIff (x y : Nat) : NLt x y ↔ x<y := nLeIff _ _

abbrev VecShift := ∀ n i,NLt i n→NLt (i+1) (n+1)

abbrev VecUnshift := ∀ n i,NLt (i+1) (n+1)→NLt i n

abbrev VecZero := ∀ n,NLt 0 (n+1)

abbrev SortStrict := ∀ i j:Nat,NLe i j→(i=j→False)→NLt i j

abbrev SortTrans := ∀ i j k:Nat,NLt i j→NLt j k→NLt i k

end Peanlib.ScopeListSum
-- Clean Fin.cons recursor reused from the prior finite structural tuple proof.
namespace Peanlib.FinTupleCons

def zeroAt (n:Nat) : Fin (n+1) := ⟨0,Nat.succ_pos n⟩
abbrev NatMot {n:Nat} (C:Fin (n+1)→Sort u) (i:Nat) := (hi:i<n+1)→C ⟨i,hi⟩
abbrev NatBelow {n:Nat} (C:Fin (n+1)→Sort u) (i:Nat) := Nat.below (motive:=NatMot C) i
def goBody {n:Nat} {C:Fin (n+1)→Sort u} (zero:C (zeroAt n)) (step:∀ i:Fin n,C i.castSucc→C i.succ)
    (i:Nat) (f:NatBelow C i) (hi:i<n+1) : C ⟨i,hi⟩ :=
  Nat.casesOn (motive:=fun i=>(hi:i<n+1)→NatBelow C i→C ⟨i,hi⟩) i
    (fun h _=>Eq.mpr (congrArg C (Fin.eq_of_val_eq (show (⟨0,h⟩:Fin (n+1)).val=(zeroAt n).val from rfl))) zero)
    (fun j h below=>step ⟨j,Nat.lt_of_succ_lt_succ h⟩ (below.1 (Nat.lt_trans (Nat.lt_succ_self j) h))) hi f
def goCF {n:Nat} {C:Fin (n+1)→Sort u} (zero:C (zeroAt n)) (step:∀ i:Fin n,C i.castSucc→C i.succ)
    (i:Nat) (hi:i<n+1) : C ⟨i,hi⟩ := Nat.brecOn (motive:=NatMot C) i (goBody zero step) hi
def inductionCF {n:Nat} {C:Fin (n+1)→Sort u} (zero:C (zeroAt n)) (step:∀ i:Fin n,C i.castSucc→C i.succ)
    (i:Fin (n+1)) : C i := Fin.casesOn (motive:=C) i (fun v hv=>goCF zero step v hv)
def consCF {n:Nat} {α:Fin (n+1)→Sort u} (x:α (zeroAt n)) (p:∀ i:Fin n,α i.succ) (i:Fin (n+1)) : α i :=
  inductionCF x (fun j _=>p j) i

end Peanlib.FinTupleCons


namespace Peanlib.TupleCurry
open Peanlib.ScopeListSum Peanlib.FinTupleCons
universe u
abbrev Cert := type_of% Replay.exportedNegative
theorem shiftC (c:Cert) : VecShift := by
  intro n i h bad;apply c
  intro _ r;apply r;intro _ r;apply r;intro law _;exact law n i h bad
theorem zeroC (c:Cert) : VecZero := by
  intro n bad;apply c
  intro _ r;apply r;intro _ r;apply r;intro _ r;apply r;intro _ r;apply r;intro law _;exact law n bad
def headIdxPA (c:Cert) (n:Nat) : Fin (n+1) := ⟨0,(nLtIff _ _).mp (zeroC c n)⟩
def shiftIdxPA (c:Cert) {n:Nat} (i:Fin n) : Fin (n+1) := ⟨i.val+1,(nLtIff _ _).mp (shiftC c n i.val ((nLtIff _ _).mpr i.isLt))⟩
def headCode (c:Cert) {n:Nat} {A:Fin (n+1)→Sort u} (f:∀ i,A i) : A (headIdxPA c n) := f (headIdxPA c n)
def tailCode (c:Cert) {n:Nat} {A:Fin (n+1)→Sort u} (f:∀ i,A i) : ∀ i:Fin n,A (shiftIdxPA c i) := fun i=>f (shiftIdxPA c i)

abbrev ArityMot (n:Nat) := (Fin n→Type u)→Type u→Type u
def arityBody (c:Cert) (n:Nat) (b:Nat.below (motive:=ArityMot.{u}) n) (p:Fin n→Type u) (τ:Type u) : Type u :=
  (match (motive:=(n:Nat)→(Fin n→Type u)→Type u→Nat.below (motive:=ArityMot.{u}) n→Type u) n,p,τ with
  | 0,_,τ=>fun _=>τ
  | k+1,p,τ=>fun b=>headCode c p→b.1 (tailCode c p) τ) b
def arityCF (c:Cert) {n:Nat} (p:Fin n→Type u) (τ:Type u) : Type u :=
  Nat.brecOn (motive:=ArityMot.{u}) n (arityBody c) p τ
abbrev UncMot (c:Cert) (n:Nat) := (p:Fin n→Type u)→(τ:Type u)→arityCF c p τ→((i:Fin n)→p i)→τ
def uncBody (c:Cert) (n:Nat) (b:Nat.below (motive:=UncMot.{u} c) n) (p:Fin n→Type u) (τ:Type u) (f:arityCF c p τ) : ((i:Fin n)→p i)→τ :=
  (match (motive:=(n:Nat)→(p:Fin n→Type u)→(τ:Type u)→arityCF c p τ→Nat.below (motive:=UncMot.{u} c) n→((i:Fin n)→p i)→τ) n,p,τ,f with
  | 0,_,_,f=>fun _ _=>f
  | k+1,p,τ,f=>fun b args=>b.1 (tailCode c p) τ (f (headCode c args)) (tailCode c args)) b
def uncurryCF (c:Cert) {n:Nat} {p:Fin n→Type u} {τ:Type u} (f:arityCF c p τ) : ((i:Fin n)→p i)→τ :=
  Nat.brecOn (motive:=UncMot.{u} c) n (uncBody c) p τ f
abbrev CurMot (c:Cert) (n:Nat) := (p:Fin n→Type u)→(τ:Type u)→(((i:Fin n)→p i)→τ)→arityCF c p τ
def curryBody (c:Cert) (n:Nat) (b:Nat.below (motive:=CurMot.{u} c) n) (p:Fin n→Type u) (τ:Type u) (f:((i:Fin n)→p i)→τ) : arityCF c p τ :=
  (match (motive:=(n:Nat)→(p:Fin n→Type u)→(τ:Type u)→(((i:Fin n)→p i)→τ)→Nat.below (motive:=CurMot.{u} c) n→arityCF c p τ) n,p,τ,f with
  | 0,_,_,f=>fun _=>f (fun i=>isEmptyElim i)
  | k+1,p,τ,f=>fun b a=>b.1 (tailCode c p) τ (fun args=>f (consCF a args))) b
def curryCF (c:Cert) {n:Nat} {p:Fin n→Type u} {τ:Type u} (f:((i:Fin n)→p i)→τ) : arityCF c p τ :=
  Nat.brecOn (motive:=CurMot.{u} c) n (curryBody c) p τ f

theorem uncSuccPA (c:Cert) {n:Nat} {p:Fin (n+1)→Type u} {τ:Type u} (f:arityCF c p τ) (args:∀ i,p i) :
    uncurryCF c f args=uncurryCF c (p:=tailCode c p) (f (headCode c args)) (tailCode c args) :=
  Eq.refl (uncurryCF c (p:=tailCode c p) (f (headCode c args)) (tailCode c args))
theorem uncConsPA (c:Cert) {n:Nat} {A:Type u} {p:Fin n→Type u} {τ:Type u}
    (f:arityCF c (consCF (α:=fun _=>Type u) A p) τ) (a:A) (args:∀ i,p i) :
    uncurryCF c f (consCF a args)=uncurryCF c (p:=p) (f a) args :=
  uncSuccPA c f (consCF a args)
theorem currySuccPA (c:Cert) {n:Nat} {p:Fin (n+1)→Type u} {τ:Type u} (f:(∀ i,p i)→τ) (a:p (headIdxPA c n)) :
    curryCF c f a=curryCF c (p:=tailCode c p) (fun args=>f (consCF a args)) :=
  Eq.refl (curryCF c (p:=tailCode c p) (fun args=>f (consCF a args)))
theorem curryConsPA (c:Cert) {n:Nat} {A:Type u} {p:Fin n→Type u} {τ:Type u}
    (f:(∀ i,consCF (α:=fun _=>Type u) A p i)→τ) (a:A) :
    curryCF c f a=curryCF c (p:=p) (fun args=>f (consCF a args)) :=
  currySuccPA c f a

def secondIdxPA (c:Cert) : Fin 2 := shiftIdxPA c (headIdxPA c 0)
def packTwoCF (c:Cert) (p:Fin 2→Type u) (args:∀ i,p i) : p (headIdxPA c 1) × p (secondIdxPA c) :=
  ⟨args (headIdxPA c 1),args (secondIdxPA c)⟩
def unpackTwoCF (c:Cert) (p:Fin 2→Type u) (a:p (headIdxPA c 1) × p (secondIdxPA c)) : ∀ i:Fin 2,p i :=
  consCF a.1 (consCF a.2 (fun i=>isEmptyElim i))
theorem curryTwoPA (c:Cert) {p:Fin 2→Type u} {τ:Type u} (f:(∀ i,p i)→τ) :
    curryCF c f=Function.curry (f ∘ unpackTwoCF c p) :=
  Eq.refl (fun x y=>f (unpackTwoCF c p (x,y)))
theorem uncurryTwoPA (c:Cert) (p:Fin 2→Type u) (τ:Type u) (f:arityCF c p τ) :
    uncurryCF c f=Function.uncurry f ∘ packTwoCF c p :=
  Eq.refl (fun args:(∀ i:Fin 2,p i)=>f (args (headIdxPA c 1)) (args (secondIdxPA c)))
end Peanlib.TupleCurry

universe u
open Peanlib.TupleCurry Peanlib.FinTupleCons

namespace Peanlib.ScopeListSum
theorem scopeExact_tuple_curry_2088c64088cc5e8a : ∀ {n:Nat} {A:Type u} {p:Fin n→Type u} {τ:Type u} (f:arityCF Replay.exportedNegative (consCF (α:=fun _=>Type u) A p) τ) (a:A) (args:∀ i,p i),uncurryCF Replay.exportedNegative f (consCF a args)=uncurryCF Replay.exportedNegative (p:=p) (f a) args := by
  intro n A p τ f a args
  exact uncConsPA Replay.exportedNegative f a args

theorem scopeExact_tuple_curry_4b32e99c35703ed5 : ∀ {n:Nat} {p:Fin (n+1)→Type u} {τ:Type u} (f:arityCF Replay.exportedNegative p τ) (args:∀ i,p i),uncurryCF Replay.exportedNegative f args=uncurryCF Replay.exportedNegative (p:=tailCode Replay.exportedNegative p) (f (headCode Replay.exportedNegative args)) (tailCode Replay.exportedNegative args) := by
  intro n p τ f args
  exact uncSuccPA Replay.exportedNegative f args

theorem scopeExact_tuple_curry_cc49df4fcfe73598 : ∀ {n:Nat} {A:Type u} {p:Fin n→Type u} {τ:Type u} (f:(∀ i,consCF (α:=fun _=>Type u) A p i)→τ) (a:A),curryCF Replay.exportedNegative f a=curryCF Replay.exportedNegative (p:=p) (fun args=>f (consCF a args)) := by
  intro n A p τ f a
  exact curryConsPA Replay.exportedNegative f a

theorem scopeExact_tuple_curry_151fe822410dbac5 : ∀ {n:Nat} {p:Fin (n+1)→Type u} {τ:Type u} (f:(∀ i,p i)→τ) (a:p (headIdxPA Replay.exportedNegative n)),curryCF Replay.exportedNegative f a=curryCF Replay.exportedNegative (p:=tailCode Replay.exportedNegative p) (fun args=>f (consCF a args)) := by
  intro n p τ f a
  exact currySuccPA Replay.exportedNegative f a

theorem scopeExact_tuple_curry_f30f15d92f36c29e : ∀ {p:Fin 2→Type u} {τ:Type u} (f:(∀ i,p i)→τ),curryCF Replay.exportedNegative f=Function.curry (f ∘ unpackTwoCF Replay.exportedNegative p) := by
  intro p τ f
  exact curryTwoPA Replay.exportedNegative f

theorem scopeExact_tuple_curry_b29b696f43cdf6f2 : ∀ (p:Fin 2→Type u) (τ:Type u) (f:arityCF Replay.exportedNegative p τ),uncurryCF Replay.exportedNegative f=Function.uncurry f ∘ packTwoCF Replay.exportedNegative p := by
  intro p τ f
  exact uncurryTwoPA Replay.exportedNegative p τ f

theorem scopeExact_tuple_curry_f0be76bff727c123 : ∀ {A B:Type u} (f:(Fin 2→A)→B),curryCF Replay.exportedNegative (p:=fun _=>A) f=Function.curry (f ∘ unpackTwoCF Replay.exportedNegative (fun _=>A)) := by
  intro A B f
  exact curryTwoPA Replay.exportedNegative (p:=fun _=>A) f

theorem scopeExact_tuple_curry_37f1848ff7b3e31d : ∀ {A B:Type u} (f:arityCF Replay.exportedNegative (n:=2) (fun _=>A) B),uncurryCF Replay.exportedNegative f=Function.uncurry f ∘ packTwoCF Replay.exportedNegative (fun _=>A) := by
  intro A B f
  exact uncurryTwoPA Replay.exportedNegative (fun _=>A) B f

end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.scopeExact_tuple_curry_2088c64088cc5e8a
#print axioms Peanlib.ScopeListSum.scopeExact_tuple_curry_4b32e99c35703ed5
#print axioms Peanlib.ScopeListSum.scopeExact_tuple_curry_cc49df4fcfe73598
#print axioms Peanlib.ScopeListSum.scopeExact_tuple_curry_151fe822410dbac5
#print axioms Peanlib.ScopeListSum.scopeExact_tuple_curry_f30f15d92f36c29e
#print axioms Peanlib.ScopeListSum.scopeExact_tuple_curry_b29b696f43cdf6f2
#print axioms Peanlib.ScopeListSum.scopeExact_tuple_curry_f0be76bff727c123
#print axioms Peanlib.ScopeListSum.scopeExact_tuple_curry_37f1848ff7b3e31d

open Lean Meta Elab Command
set_option linter.unusedVariables false
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Function.FromTypes.uncurry_apply_cons
  let proof := `Peanlib.ScopeListSum.scopeExact_tuple_curry_2088c64088cc5e8a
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
#print axioms Peanlib.ScopeListSum.scopeExact_tuple_curry_2088c64088cc5e8a

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Function.FromTypes.uncurry_apply_succ
  let proof := `Peanlib.ScopeListSum.scopeExact_tuple_curry_4b32e99c35703ed5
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
#print axioms Peanlib.ScopeListSum.scopeExact_tuple_curry_4b32e99c35703ed5

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Function.FromTypes.curry_apply_cons
  let proof := `Peanlib.ScopeListSum.scopeExact_tuple_curry_cc49df4fcfe73598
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
#print axioms Peanlib.ScopeListSum.scopeExact_tuple_curry_cc49df4fcfe73598

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Function.FromTypes.curry_apply_succ
  let proof := `Peanlib.ScopeListSum.scopeExact_tuple_curry_151fe822410dbac5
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
#print axioms Peanlib.ScopeListSum.scopeExact_tuple_curry_151fe822410dbac5

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Function.FromTypes.curry_two_eq_curry
  let proof := `Peanlib.ScopeListSum.scopeExact_tuple_curry_f30f15d92f36c29e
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
#print axioms Peanlib.ScopeListSum.scopeExact_tuple_curry_f30f15d92f36c29e

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Function.FromTypes.uncurry_two_eq_uncurry
  let proof := `Peanlib.ScopeListSum.scopeExact_tuple_curry_b29b696f43cdf6f2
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
#print axioms Peanlib.ScopeListSum.scopeExact_tuple_curry_b29b696f43cdf6f2

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Function.OfArity.curry_two_eq_curry
  let proof := `Peanlib.ScopeListSum.scopeExact_tuple_curry_f0be76bff727c123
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
#print axioms Peanlib.ScopeListSum.scopeExact_tuple_curry_f0be76bff727c123

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Function.OfArity.uncurry_two_eq_uncurry
  let proof := `Peanlib.ScopeListSum.scopeExact_tuple_curry_37f1848ff7b3e31d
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
#print axioms Peanlib.ScopeListSum.scopeExact_tuple_curry_37f1848ff7b3e31d
