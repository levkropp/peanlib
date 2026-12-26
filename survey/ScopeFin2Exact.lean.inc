namespace Peanlib.ScopeListSum
abbrev F2Pair (P Q:Prop):Prop := (P→Q→False)→False
abbrev F2Zero := ∀ n:Nat,NLt 0 (n+1)
abbrev F2Shift := ∀ n i:Nat,NLt i n→NLt (i+1) (n+1)
abbrev F2Unshift := ∀ n i:Nat,NLt (i+1) (n+1)→NLt i n
abbrev F2Left := ∀ n i j:Nat,i+j+1=n→(i+1)+j+1=n+1
abbrev F2Right := ∀ n i j:Nat,i+j+1=n→i+(j+1)+1=n+1
abbrev F2Unique := ∀ n i j k:Nat,i+j+1=n→i+k+1=n→j=k
abbrev F2Cert := F2Pair F2Zero (F2Pair F2Shift (F2Pair F2Unshift (F2Pair F2Left (F2Pair F2Right F2Unique))))
theorem f2Zero (c:F2Cert) (n:Nat) : 0<n+1 := (nLtIff _ _).mp (fun no=>c (fun z _=>z n no))
theorem f2Shift (c:F2Cert) {n i:Nat} (h:i<n) : i+1<n+1 :=
  (nLtIff _ _).mp (fun no=>c (fun _ rest=>rest (fun law _=>law n i ((nLtIff _ _).mpr h) no)))
theorem f2Unshift (c:F2Cert) {n i:Nat} (h:i+1<n+1) : i<n :=
  (nLtIff _ _).mp (fun no=>c (fun _ rest=>rest (fun _ rest=>rest (fun law _=>law n i ((nLtIff _ _).mpr h) no))))
theorem f2Left (c:F2Cert) (n i j:Nat) (h:i+j+1=n) : i+1+j+1=n+1 := by
  apply Decidable.byContradiction
  intro no
  exact c (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun law _=>no (law n i j h)))))
theorem f2Right (c:F2Cert) (n i j:Nat) (h:i+j+1=n) : i+(j+1)+1=n+1 := by
  apply Decidable.byContradiction
  intro no
  exact c (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun law _=>no (law n i j h))))))
theorem f2Unique (c:F2Cert) (n i j k:Nat) (h:i+j+1=n) (g:i+k+1=n) : j=k := by
  apply Decidable.byContradiction
  intro no
  exact c (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ law=>no (law n i j k h g))))))
theorem f2BoundPA (c:F2Cert) {n:Nat} (i:Fin2 n) : i.toNat<n := by
  induction i with
  | fz=>exact f2Zero c _
  | fs i ih=>exact f2Shift c ih
-- Clean native recursor instances: no proposition extensionality in finite
-- bound proofs. Kernel checks against the actual raw recursors use proof
-- irrelevance, not a new extensional equivalence of functions.
def f2ZeroCF (n:Nat) : Fin (n+1) := ⟨0,Nat.zero_lt_succ n⟩
def f2SuccCF {n:Nat} (i:Fin n) : Fin (n+1) := ⟨i.val+1,Nat.succ_le_succ i.isLt⟩
def f2ToBody {n:Nat} (i:Fin2 n) (b:Fin2.below (motive:=fun n _=>Fin n) i) : Fin n :=
  match n,i with
  | _,Fin2.fz=>f2ZeroCF _
  | _,Fin2.fs _=>f2SuccCF b.1
noncomputable def f2ToCF {n:Nat} (i:Fin2 n) : Fin n :=
  Fin2.brecOn (motive:=fun n _=>Fin n) i @f2ToBody
def f2OfBody (n:Nat) (b:Nat.below (motive:=fun n=>Fin n→Fin2 n) n) (i:Fin n) : Fin2 n :=
  (match (motive:=(n:Nat)→(_:Fin n)→Nat.below (motive:=fun n=>Fin n→Fin2 n) n→Fin2 n) n,i with
  | 0,i=>fun _=>Fin.elim0 i
  | _+1,⟨0,_⟩=>fun _=>Fin2.fz
  | _+1,⟨i+1,h⟩=>fun b=>Fin2.fs (b.1 ⟨i,Nat.le_of_succ_le_succ h⟩)) b
def f2OfCF {n:Nat} (i:Fin n) : Fin2 n :=
  Nat.brecOn (motive:=fun n=>Fin n→Fin2 n) n f2OfBody i
theorem f2ToValuePA (_c:F2Cert) {n:Nat} (i:Fin2 n) : (f2ToCF i).val=i.toNat := by
  induction i with
  | fz=>rfl
  | fs i ih=>exact congrArg Nat.succ ih
theorem f2OfValuePA (c:F2Cert) {n:Nat} (i:Fin n) : (f2OfCF i).toNat=i.val := by
  induction n with
  | zero=>exact Fin.elim0 i
  | succ n ih=>
    obtain ⟨i,h⟩:=i
    cases i with
    | zero=>rfl
    | succ i=>exact congrArg Nat.succ (ih ⟨i,f2Unshift c h⟩)
theorem f2OfToDirect {n:Nat} (i:Fin2 n) : f2OfCF (f2ToCF i)=i := by
  induction i with
  | fz=>rfl
  | fs i ih=>exact congrArg Fin2.fs ih
theorem f2ValueInjPA (c:F2Cert) {n:Nat} (i j:Fin2 n) (e:i.toNat=j.toNat) : i=j := by
  have eqFin:f2ToCF i=f2ToCF j:=Fin.eq_of_val_eq ((f2ToValuePA c i).trans (e.trans (f2ToValuePA c j).symm))
  exact (f2OfToDirect i).symm.trans ((congrArg f2OfCF eqFin).trans (f2OfToDirect j))
theorem f2CastValueCF {n:Nat} (i:Fin2 n) : i.castSucc.toNat=i.toNat := by
  induction i with
  | fz=>rfl
  | fs i ih=>exact congrArg Nat.succ ih
theorem f2LastValueCF (n:Nat) : (@Fin2.last n).toNat=n := by
  induction n with
  | zero=>rfl
  | succ n ih=>exact congrArg Nat.succ ih
theorem f2ComplementPA (c:F2Cert) {n:Nat} (i:Fin2 n) : i.toNat+i.rev.toNat+1=n := by
  induction i with
  | fz=>
    rename_i n
    change 0+(@Fin2.last n).toNat+1=n+1
    rw [f2LastValueCF,Nat.zero_add]
  | fs i ih=>
    change (i.toNat+1)+i.rev.castSucc.toNat+1=_
    rw [f2CastValueCF]
    exact f2Left c _ _ _ ih
theorem f2RevLastPA (c:F2Cert) (n:Nat) : (@Fin2.last n).rev=Fin2.fz := by
  apply f2ValueInjPA c
  have h:=f2ComplementPA c (@Fin2.last n)
  rw [f2LastValueCF] at h
  exact f2Unique c (n+1) n _ 0 h (by rw [Nat.add_zero])
theorem f2RevCastPA (c:F2Cert) {n:Nat} (i:Fin2 n) : i.castSucc.rev=Fin2.fs i.rev := by
  apply f2ValueInjPA c
  have h:=f2ComplementPA c i.castSucc
  rw [f2CastValueCF] at h
  exact f2Unique c (n+1) i.toNat _ _ h (f2Right c n _ _ (f2ComplementPA c i))
theorem f2RevRevPA (c:F2Cert) {n:Nat} (i:Fin2 n) : i.rev.rev=i := by
  apply f2ValueInjPA c
  have h:=f2ComplementPA c i
  have g:=f2ComplementPA c i.rev
  rw [Nat.add_comm i.toNat i.rev.toNat] at h
  exact f2Unique c n i.rev.toNat _ _ g h
theorem f2ToFS (c:F2Cert) {n:Nat} (i:Fin2 n) : f2ToCF (Fin2.fs i)=f2SuccCF (f2ToCF i) := by
  apply Fin.eq_of_val_eq
  exact (f2ToValuePA c _).trans (congrArg Nat.succ (f2ToValuePA c i)).symm
theorem f2OfZero (c:F2Cert) (n:Nat) : f2OfCF (f2ZeroCF n)=(@Fin2.fz n) :=
  f2ValueInjPA c _ _ (f2OfValuePA c _)
theorem f2OfSucc (c:F2Cert) {n:Nat} (i:Fin n) : f2OfCF (f2SuccCF i)=Fin2.fs (f2OfCF i) := by
  apply f2ValueInjPA c
  exact (f2OfValuePA c _).trans (congrArg Nat.succ (f2OfValuePA c i)).symm
theorem f2ToOf (c:F2Cert) {n:Nat} (i:Fin n) : f2ToCF (f2OfCF i)=i :=
  Fin.eq_of_val_eq ((f2ToValuePA c _).trans (f2OfValuePA c i))
theorem f2OfTo (c:F2Cert) {n:Nat} (i:Fin2 n) : f2OfCF (f2ToCF i)=i :=
  f2ValueInjPA c _ _ ((f2OfValuePA c _).trans (f2ToValuePA c i))
end Peanlib.ScopeListSum
