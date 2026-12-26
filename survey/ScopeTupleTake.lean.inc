namespace Peanlib.TupleTake
open Peanlib.ScopeListSum
universe u
abbrev Cert := type_of% Replay.exportedNegative
abbrev NP (P Q:Prop) := (P→Q→False)→False
theorem boundPA (c:Cert) {i m n:Nat} (hi:i<m) (h:m≤n) : i<n :=
  (nLtIff _ _).mp (fun no=>c (fun law _=>law i m n ((nLtIff _ _).mpr hi) ((nLeIff _ _).mpr h) no))
theorem mulLePA (c:Cert) {m n:Nat} (k:Nat) (h:m≤n) : m*k≤n*k :=
  (nLeIff _ _).mp (fun no=>c (fun _ rest=>rest (fun law _=>law m n k ((nLeIff _ _).mpr h) no)))
theorem mulBoundPA (c:Cert) {i m n:Nat} (k:Nat) (hi:i<m*k) (h:m≤n) : i<n*k :=
  (nLtIff _ _).mp (fun no=>c (fun _ rest=>rest (fun _ rest=>rest (fun law _=>law i m n k ((nLtIff _ _).mpr hi) ((nLeIff _ _).mpr h) no))))
theorem mulPosPA (c:Cert) {m k:Nat} (i:Fin (m*k)) : 0<k :=
  (nLtIff _ _).mp (fun no=>c (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun law _=>law i.val m k ((nLtIff _ _).mpr i.isLt) no)))))
abbrev D (i k q r:Nat) := NP (NLt r k) (k*q+r=i)
theorem divGraph (i k:Nat) (hk:0<k) : D i k (i/k) (i%k) :=
  fun no=>no ((nLtIff _ _).mpr (Nat.mod_lt _ hk)) (Peanlib.Compare.splitNat hk i)
theorem remUniquePA (c:Cert) {i k q r p z:Nat} (h:D i k q r) (g:D i k p z) : r=z :=
  Decidable.byContradiction (fun no=>c (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ law=>no (law i k q r p z h g))))))
def castCF (c:Cert) {m n:Nat} (h:m≤n) (i:Fin m) : Fin n := ⟨i.val,boundPA c i.isLt h⟩
def castRef {m n:Nat} (h:m≤n) (i:Fin m) : Fin n := ⟨i.val,Nat.lt_of_lt_of_le i.isLt h⟩
def takeCF (c:Cert) {n:Nat} {α:Fin n→Sort u} (m:Nat) (h:m≤n) (v:∀ i,α i) :
    ∀ i:Fin m,α (castCF c h i) := fun i=>v (castCF c h i)
def initCF {n:Nat} {α:Fin (n+1)→Sort u} (v:∀ i,α i) : ∀ i:Fin n,α i.castSucc := fun i=>v i.castSucc
theorem takeApplyPA (c:Cert) {n:Nat} {α:Fin n→Sort u} (m:Nat) (h:m≤n) (v:∀ i,α i) (i:Fin m) :
    takeCF c m h v i=v (castRef h i) :=
  Eq.refl (v (castCF c h i))
theorem takeOnePA (c:Cert) {n:Nat} {α:Fin (n+1)→Sort u} (v:∀ i,α i) :
    takeCF c 1 (Nat.le_add_left 1 n) v=(fun i=>v (castRef (Nat.le_add_left 1 n) i)) :=
  Eq.refl (takeCF c 1 (Nat.le_add_left 1 n) v)
theorem takeInitEqPA (c:Cert) {n:Nat} {α:Fin (n+1)→Sort u} (v:∀ i,α i) :
    takeCF c n (Nat.le_succ n) v=initCF v :=
  Eq.refl (takeCF c n (Nat.le_succ n) v)
theorem takeSelfPA (c:Cert) {n:Nat} {α:Fin n→Sort u} (v:∀ i,α i) :
    takeCF c n (Nat.le_refl n) v=v := Eq.refl (takeCF c n (Nat.le_refl n) v)
theorem takeTakePA (c:Cert) {n:Nat} {α:Fin n→Sort u} {m k:Nat} (h:m≤k) (g:k≤n) (v:∀ i,α i) :
    takeCF c m h (takeCF c k g v)=takeCF c m (Nat.le_trans h g) v :=
  Eq.refl (fun i=>v (castCF c g (castCF c h i)))
theorem takeInitPA (c:Cert) {n:Nat} {α:Fin (n+1)→Sort u} (m:Nat) (h:m≤n) (v:∀ i,α i) :
    takeCF c m h (initCF v)=takeCF c m (Nat.le_succ_of_le h) v :=
  Eq.refl (fun i=>v (castCF c h i).castSucc)
def modCode (c:Cert) {m k:Nat} (i:Fin (m*k)) : Fin k := ⟨i.val%k,Nat.mod_lt _ (mulPosPA c i)⟩
theorem modPosRef {m k:Nat} (i:Fin (m*k)) : 0<k :=
  Nat.pos_of_ne_zero (fun e=>Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq i.isLt ((congrArg (Nat.mul m) e).trans rfl)))
def modRef {m k:Nat} (i:Fin (m*k)) : Fin k := ⟨i.val%k,Nat.mod_lt _ (modPosRef i)⟩
def repeatCF (c:Cert) {k:Nat} {A:Sort u} (m:Nat) (a:Fin k→A) : Fin (m*k)→A := fun i=>a (modCode c i)
theorem modCorrespondencePA (c:Cert) {m k:Nat} (i:Fin (m*k)) : modCode c i=modRef i :=
  Fin.eq_of_val_eq (remUniquePA c (divGraph i.val k (mulPosPA c i)) (divGraph i.val k (modPosRef i)))
theorem repeatApplyPA (c:Cert) {m k:Nat} {A:Sort u} (a:Fin k→A) (i:Fin (m*k)) :
    repeatCF c m a i=a (modRef i) := congrArg a (modCorrespondencePA c i)
def takeRepeatViaBound (c:Cert) {n k:Nat} {A:Type u} (m:Nat) (h:m≤n) (a:Fin k→A) : Fin (m*k)→A :=
  fun i=>repeatCF c n a ⟨i.val,mulBoundPA c k i.isLt h⟩
theorem takeRepeatPA (c:Cert) {n k:Nat} {A:Type u} (m:Nat) (h:m≤n) (a:Fin k→A) :
    takeCF c (m*k) (mulLePA c k h) (repeatCF c n a)=repeatCF c m a :=
  Eq.refl (takeRepeatViaBound c m h a)
end Peanlib.TupleTake
