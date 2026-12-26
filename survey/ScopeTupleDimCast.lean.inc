namespace Peanlib.TupleDimCast
open Peanlib.FinTableBase Peanlib.FinTupleIndex Peanlib.FinTupleInsert
universe u
abbrev C := Peanlib.FinTupleIndex.Cert
def castRef {n m:Nat} (h:n=m) (i:Fin n) : Fin m := ⟨i.val,h ▸ i.isLt⟩
def appendChecked (c:C) {n m:Nat} {A:Sort u} (xs:Fin n→A) (ys:Fin m→A) :
    {f:Fin (n+m)→A//(∀ i:Fin n,f (Fin.castAdd m i)=xs i) ∧ (∀ j:Fin m,f (Fin.natAdd n j)=ys j)} :=
  ⟨appendCF xs ys,⟨appendLeft c xs ys,appendRight c xs ys⟩⟩
theorem appendCastLeftPA (c:C) {A:Sort u} {n m:Nat} (xs:Fin n→A) (ys:Fin m→A) (k:Nat) (h:k=n) :
    (appendChecked c (xs ∘ castRef h) ys).val=(appendChecked c xs ys).val ∘ castRef (congrArg (fun t=>t+m) h) := by
  cases h
  exact Eq.refl (appendChecked c xs ys).val
theorem appendCastRightPA (c:C) {A:Sort u} {n m:Nat} (xs:Fin n→A) (ys:Fin m→A) (k:Nat) (h:k=m) :
    (appendChecked c xs (ys ∘ castRef h)).val=(appendChecked c xs ys).val ∘ castRef (congrArg (fun t=>n+t) h) := by
  cases h
  exact Eq.refl (appendChecked c xs ys).val
def snocZeroChecked (c:C) {A:Sort u} (p:Fin 0→A) (x:A) :
    {q:Fin 1→A//∀ i,q i=x} := by
  refine ⟨Fin.snoc (α:=fun _=>A) p x,?_⟩
  intro i
  have e:i=Fin.last 0:=Fin.eq_of_val_eq (lastIndex c 0 i.val ((nLeIff _ _).mpr (Nat.zero_le _)) ((nLtIff _ _).mpr i.isLt))
  exact Eq.mpr (congrArg (fun j=>Fin.snoc (α:=fun _=>A) p x j=x) e) (snocLast c (n:=0) (α:=fun _=>A) p x)
theorem snocZeroPA (c:C) {A:Sort u} (p:Fin 0→A) (x:A) :
    (snocZeroChecked c p x).val=(fun _=>x) :=
  Eq.refl (snocZeroChecked c p x).val
end Peanlib.TupleDimCast
