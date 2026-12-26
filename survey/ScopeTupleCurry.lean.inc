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
