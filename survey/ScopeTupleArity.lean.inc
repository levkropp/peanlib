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
