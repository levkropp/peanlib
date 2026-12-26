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

namespace Peanlib.TupleCurry
open Peanlib.FinTupleCons
universe u
abbrev ConstMot (c:Cert) (n:Nat) := (p:Fin n→Type u)→(τ:Type u)→τ→arityCF c p τ
def constBody (c:Cert) (n:Nat) (b:Nat.below (motive:=ConstMot.{u} c) n) (p:Fin n→Type u) (τ:Type u) (t:τ) : arityCF c p τ :=
  (match (motive:=(n:Nat)→(p:Fin n→Type u)→(τ:Type u)→τ→Nat.below (motive:=ConstMot.{u} c) n→arityCF c p τ) n,p,τ,t with
  | 0,_,_,t=>fun _=>t
  | k+1,p,τ,t=>fun b _=>b.1 (tailCode c p) τ t) b
def constCF (c:Cert) {n:Nat} (p:Fin n→Type u) {τ:Type u} (t:τ) : arityCF c p τ :=
  Nat.brecOn (motive:=ConstMot.{u} c) n (constBody c) p τ t
def emptyTypesCF : Fin 0→Type u := fun i=>Fin.elim0 i
def homCF (c:Cert) (A B:Type u) (n:Nat) : Type u := arityCF c (fun (_:Fin n)=>A) B
def homConstCF (c:Cert) (A:Type u) {B:Type u} (b:B) (n:Nat) : homCF c A B n :=
  constCF c (fun (_:Fin n)=>A) b
theorem arityZeroPA (c:Cert) (p:Fin 0→Type u) (τ:Type u) : arityCF c p τ=τ :=
  Eq.refl (arityCF c p τ)
theorem arityNilPA (c:Cert) (τ:Type u) : arityCF c emptyTypesCF τ=τ :=
  arityZeroPA c emptyTypesCF τ
theorem aritySuccPA (c:Cert) {n:Nat} (p:Fin (n+1)→Type u) (τ:Type u) :
    arityCF c p τ=(headCode c p→arityCF c (tailCode c p) τ) :=
  Eq.refl (headCode c p→arityCF c (tailCode c p) τ)
theorem arityConsPA (c:Cert) {n:Nat} (A:Type u) (p:Fin n→Type u) (τ:Type u) :
    arityCF c (consCF (α:=fun _=>Type u) A p) τ=(A→arityCF c p τ) :=
  aritySuccPA c (consCF (α:=fun _=>Type u) A p) τ
theorem constZeroPA (c:Cert) (p:Fin 0→Type u) {τ:Type u} (t:τ) : constCF c p t=t :=
  Eq.refl (constCF c p t)
theorem constSuccPA (c:Cert) {n:Nat} (p:Fin (n+1)→Type u) {τ:Type u} (t:τ) :
    constCF c p t=(fun _=>constCF c (tailCode c p) t) :=
  Eq.refl (fun (_:headCode c p)=>constCF c (tailCode c p) t)
theorem constSuccApplyPA (c:Cert) {n:Nat} (p:Fin (n+1)→Type u) {τ:Type u} (t:τ) (x:p (headIdxPA c n)) :
    constCF c p t x=constCF c (tailCode c p) t :=
  Eq.refl (constCF c (tailCode c p) t)
theorem homZeroPA (c:Cert) (A B:Type u) : homCF c A B 0=B :=
  arityZeroPA c (fun _=>A) B
theorem homSuccPA (c:Cert) (A B:Type u) (n:Nat) : homCF c A B n.succ=(A→homCF c A B n) :=
  aritySuccPA c (fun _=>A) B
theorem homConstZeroPA (c:Cert) (A:Type u) {B:Type u} (b:B) : homConstCF c A b 0=b :=
  constZeroPA c (fun _=>A) b
theorem homConstSuccPA (c:Cert) (A:Type u) {B:Type u} (b:B) (n:Nat) :
    homConstCF c A b n.succ=(fun _=>homConstCF c A b n) :=
  constSuccPA c (fun _=>A) b
theorem homConstSuccApplyPA (c:Cert) (A:Type u) {B:Type u} (b:B) (n:Nat) (x:A) :
    homConstCF c A b n.succ x=homConstCF c A b n :=
  constSuccApplyPA c (fun _=>A) b x
theorem homTypePA (c:Cert) (A B:Type u) (n:Nat) :
    arityCF c (fun (_:Fin n)=>A) B=homCF c A B n :=
  Eq.refl (homCF c A B n)
end Peanlib.TupleCurry

universe u
open Peanlib.TupleCurry Peanlib.FinTupleCons

namespace Peanlib.ScopeListSum
theorem scopeExact_tuple_curry_0374d174057b6323 : ∀ (p:Fin 0→Type u) (τ:Type u),arityCF Replay.exportedNegative p τ=τ := by
  intro p τ
  exact arityZeroPA Replay.exportedNegative p τ

theorem scopeExact_tuple_curry_87d5fd84742ec3a9 : ∀ (τ:Type u),arityCF Replay.exportedNegative emptyTypesCF τ=τ := by
  intro τ
  exact arityNilPA Replay.exportedNegative τ

theorem scopeExact_tuple_curry_a333fc5e76a2e219 : ∀ {n:Nat} (p:Fin (n+1)→Type u) (τ:Type u),arityCF Replay.exportedNegative p τ=(headCode Replay.exportedNegative p→arityCF Replay.exportedNegative (tailCode Replay.exportedNegative p) τ) := by
  intro n p τ
  exact aritySuccPA Replay.exportedNegative p τ

theorem scopeExact_tuple_curry_e17852228de0ebed : ∀ {n:Nat} (A:Type u) (p:Fin n→Type u) (τ:Type u),arityCF Replay.exportedNegative (consCF (α:=fun _=>Type u) A p) τ=(A→arityCF Replay.exportedNegative p τ) := by
  intro n A p τ
  exact arityConsPA Replay.exportedNegative A p τ

theorem scopeExact_tuple_curry_13a39143d69a2625 : ∀ (p:Fin 0→Type u) {τ:Type u} (t:τ),constCF Replay.exportedNegative p t=t := by
  intro p τ t
  exact constZeroPA Replay.exportedNegative p t

theorem scopeExact_tuple_curry_b8b46c669d812fe5 : ∀ {n:Nat} (p:Fin (n+1)→Type u) {τ:Type u} (t:τ),constCF Replay.exportedNegative p t=(fun _=>constCF Replay.exportedNegative (tailCode Replay.exportedNegative p) t) := by
  intro n p τ t
  exact constSuccPA Replay.exportedNegative p t

theorem scopeExact_tuple_curry_69fcda39672ccf47 : ∀ {n:Nat} (p:Fin (n+1)→Type u) {τ:Type u} (t:τ) (x:p (headIdxPA Replay.exportedNegative n)),constCF Replay.exportedNegative p t x=constCF Replay.exportedNegative (tailCode Replay.exportedNegative p) t := by
  intro n p τ t x
  exact constSuccApplyPA Replay.exportedNegative p t x

theorem scopeExact_tuple_curry_924a84594c919720 : ∀ (A B:Type u),homCF Replay.exportedNegative A B 0=B := by
  intro A B
  exact homZeroPA Replay.exportedNegative A B

theorem scopeExact_tuple_curry_53a0763cb37a1f30 : ∀ (A B:Type u) (n:Nat),homCF Replay.exportedNegative A B n.succ=(A→homCF Replay.exportedNegative A B n) := by
  intro A B n
  exact homSuccPA Replay.exportedNegative A B n

theorem scopeExact_tuple_curry_94ab7119e86dd3dd : ∀ (A:Type u) {B:Type u} (b:B),homConstCF Replay.exportedNegative A b 0=b := by
  intro A B b
  exact homConstZeroPA Replay.exportedNegative A b

theorem scopeExact_tuple_curry_a470f26f8c973854 : ∀ (A:Type u) {B:Type u} (b:B) (n:Nat),homConstCF Replay.exportedNegative A b n.succ=(fun _=>homConstCF Replay.exportedNegative A b n) := by
  intro A B b n
  exact homConstSuccPA Replay.exportedNegative A b n

theorem scopeExact_tuple_curry_fc41a406ac8ecbfd : ∀ (A:Type u) {B:Type u} (b:B) (n:Nat) (x:A),homConstCF Replay.exportedNegative A b n.succ x=homConstCF Replay.exportedNegative A b n := by
  intro A B b n x
  exact homConstSuccApplyPA Replay.exportedNegative A b n x

theorem scopeExact_tuple_curry_d75e77bdc1dcfa71 : ∀ (A B:Type u) (n:Nat),arityCF Replay.exportedNegative (fun (_:Fin n)=>A) B=homCF Replay.exportedNegative A B n := by
  intro A B n
  exact homTypePA Replay.exportedNegative A B n

end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.scopeExact_tuple_curry_0374d174057b6323
#print axioms Peanlib.ScopeListSum.scopeExact_tuple_curry_87d5fd84742ec3a9
#print axioms Peanlib.ScopeListSum.scopeExact_tuple_curry_a333fc5e76a2e219
#print axioms Peanlib.ScopeListSum.scopeExact_tuple_curry_e17852228de0ebed
#print axioms Peanlib.ScopeListSum.scopeExact_tuple_curry_13a39143d69a2625
#print axioms Peanlib.ScopeListSum.scopeExact_tuple_curry_b8b46c669d812fe5
#print axioms Peanlib.ScopeListSum.scopeExact_tuple_curry_69fcda39672ccf47
#print axioms Peanlib.ScopeListSum.scopeExact_tuple_curry_924a84594c919720
#print axioms Peanlib.ScopeListSum.scopeExact_tuple_curry_53a0763cb37a1f30
#print axioms Peanlib.ScopeListSum.scopeExact_tuple_curry_94ab7119e86dd3dd
#print axioms Peanlib.ScopeListSum.scopeExact_tuple_curry_a470f26f8c973854
#print axioms Peanlib.ScopeListSum.scopeExact_tuple_curry_fc41a406ac8ecbfd
#print axioms Peanlib.ScopeListSum.scopeExact_tuple_curry_d75e77bdc1dcfa71

open Lean Meta Elab Command
set_option linter.unusedVariables false
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Function.fromTypes_zero
  let proof := `Peanlib.ScopeListSum.scopeExact_tuple_curry_0374d174057b6323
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
#print axioms Peanlib.ScopeListSum.scopeExact_tuple_curry_0374d174057b6323

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Function.fromTypes_nil
  let proof := `Peanlib.ScopeListSum.scopeExact_tuple_curry_87d5fd84742ec3a9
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
#print axioms Peanlib.ScopeListSum.scopeExact_tuple_curry_87d5fd84742ec3a9

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Function.fromTypes_succ
  let proof := `Peanlib.ScopeListSum.scopeExact_tuple_curry_a333fc5e76a2e219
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
#print axioms Peanlib.ScopeListSum.scopeExact_tuple_curry_a333fc5e76a2e219

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Function.fromTypes_cons
  let proof := `Peanlib.ScopeListSum.scopeExact_tuple_curry_e17852228de0ebed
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
#print axioms Peanlib.ScopeListSum.scopeExact_tuple_curry_e17852228de0ebed

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Function.FromTypes.const_zero
  let proof := `Peanlib.ScopeListSum.scopeExact_tuple_curry_13a39143d69a2625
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
#print axioms Peanlib.ScopeListSum.scopeExact_tuple_curry_13a39143d69a2625

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Function.FromTypes.const_succ
  let proof := `Peanlib.ScopeListSum.scopeExact_tuple_curry_b8b46c669d812fe5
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
#print axioms Peanlib.ScopeListSum.scopeExact_tuple_curry_b8b46c669d812fe5

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Function.FromTypes.const_succ_apply
  let proof := `Peanlib.ScopeListSum.scopeExact_tuple_curry_69fcda39672ccf47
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
#print axioms Peanlib.ScopeListSum.scopeExact_tuple_curry_69fcda39672ccf47

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Function.ofArity_zero
  let proof := `Peanlib.ScopeListSum.scopeExact_tuple_curry_924a84594c919720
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
#print axioms Peanlib.ScopeListSum.scopeExact_tuple_curry_924a84594c919720

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Function.ofArity_succ
  let proof := `Peanlib.ScopeListSum.scopeExact_tuple_curry_53a0763cb37a1f30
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
#print axioms Peanlib.ScopeListSum.scopeExact_tuple_curry_53a0763cb37a1f30

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Function.OfArity.const_zero
  let proof := `Peanlib.ScopeListSum.scopeExact_tuple_curry_94ab7119e86dd3dd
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
#print axioms Peanlib.ScopeListSum.scopeExact_tuple_curry_94ab7119e86dd3dd

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Function.OfArity.const_succ
  let proof := `Peanlib.ScopeListSum.scopeExact_tuple_curry_a470f26f8c973854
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
#print axioms Peanlib.ScopeListSum.scopeExact_tuple_curry_a470f26f8c973854

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Function.OfArity.const_succ_apply
  let proof := `Peanlib.ScopeListSum.scopeExact_tuple_curry_fc41a406ac8ecbfd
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
#print axioms Peanlib.ScopeListSum.scopeExact_tuple_curry_fc41a406ac8ecbfd

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Function.FromTypes.fromTypes_fin_const
  let proof := `Peanlib.ScopeListSum.scopeExact_tuple_curry_d75e77bdc1dcfa71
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
#print axioms Peanlib.ScopeListSum.scopeExact_tuple_curry_d75e77bdc1dcfa71
