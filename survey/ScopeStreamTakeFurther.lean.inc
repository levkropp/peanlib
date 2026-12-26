namespace Peanlib.StreamTakeFurther
open Stream' Peanlib.ScopeListSum Peanlib.StreamTake
universe u v
theorem takeLenAppendCF {α:Type u} (l r:List α) : (l++r).take l.length=l := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact congrArg (List.cons a) ih
theorem dropLenAppendCF {α:Type u} (l r:List α) : (l++r).drop l.length=r := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact ih
theorem takeAllCF {α:Type u} (l:List α) (n:Nat) (h:l.length≤n) : l.take n=l := by
  induction l generalizing n with
  | nil=>cases n <;> rfl
  | cons a l ih=>
    cases n with
    | zero=>exact False.elim (Nat.not_succ_le_zero _ h)
    | succ n=>exact congrArg (List.cons a) (ih n (Nat.le_of_succ_le_succ h))
theorem leAddWitnessCF {m n:Nat} (h:m≤n) : ∃ k,n=m+k := by
  induction h with
  | refl=>exact ⟨0,rfl⟩
  | step _ ih=>obtain ⟨k,e⟩:=ih;exact ⟨k+1,congrArg Nat.succ e⟩
theorem minRightCF {n m:Nat} (h:m≤n) : min n m=m := by
  rw [Nat.min_def]
  by_cases h':n≤m
  · rw [if_pos h'];exact Nat.le_antisymm h' h
  · rw [if_neg h']
theorem minLeftCF {n m:Nat} (h:n≤m) : min n m=n := by rw [Nat.min_def,if_pos h]
theorem takeTakePA (c:Cert) {α:Type u} (s:Stream' α) (m n:Nat) : (s.take n).take m=s.take (min n m) := by
  rcases Nat.le_total m n with h|h
  · obtain ⟨k,e⟩:=leAddWitnessCF h
    have mn:min n m=m:=minRightCF h
    rw [mn,e,takeAddPA c]
    have len:=lengthTakePA c s m
    have hr:=takeLenAppendCF (s.take m) ((s.drop m).take k)
    rw [len] at hr
    exact hr
  · rw [minLeftCF h]
    exact takeAllCF (s.take n) m ((lengthTakePA c s n).symm ▸ h)
theorem takeDropPA (c:Cert) {α:Type u} (s:Stream' α) (m n:Nat) : (s.drop m).take n=(s.take (m+n)).drop m := by
  rw [takeAddPA c]
  have len:=lengthTakePA c s m
  exact (len ▸ dropLenAppendCF (s.take m) ((s.drop m).take n)).symm
theorem takePrefixPA (c:Cert) {α:Type u} (s:Stream' α) (m n:Nat) (h:m≤n) : s.take m<+:s.take n := by
  obtain ⟨k,e⟩:=leAddWitnessCF h
  exact ⟨(s.drop m).take k, (takeAddPA c s m k).symm.trans (congrArg (fun i=>s.take i) e.symm)⟩
theorem lengthAppendPA (c:Cert) {α:Type u} (l r:List α) : (l++r).length=l.length+r.length := by
  induction l with
  | nil=>change r.length=0+r.length;rw [Peanlib.FunctionIterate.addComm (ac c) 0 r.length,Peanlib.FunctionIterate.addZero (ac c) r.length]
  | cons a l ih=>change (l++r).length+1=(l.length+1)+r.length;rw [succAddPA c,ih]
theorem takePrefixIffPA (c:Cert) {α:Type u} (s:Stream' α) (m n:Nat) : s.take m<+:s.take n↔m≤n := by
  refine ⟨?_,takePrefixPA c s m n⟩
  intro h
  obtain ⟨t,e⟩:=h
  have el:=congrArg List.length e
  rw [lengthAppendPA c,lengthTakePA c,lengthTakePA c] at el
  exact el ▸ Nat.le_add_right m t.length
theorem appendTakeBoundPA (c:Cert) {α:Type u} (l:List α) (s:Stream' α) (n:Nat) (h:n≤l.length) :
    (appendStream' l s).take n=l.take n := by
  induction l generalizing n with
  | nil=>have e:n=0:=Nat.eq_zero_of_le_zero h;subst n;rfl
  | cons a l ih=>
    cases n with
    | zero=>rfl
    | succ n=>
      exact congrArg (List.cons a) (ih n ((nLeIff _ _).mp (Peanlib.SeqPrefix.sLEUnshift (pc c) n l.length ((nLeIff _ _).mpr h))))
theorem appendLeftInjectivePA (c:Cert) {α:Type u} (l r:List α) (s t:Stream' α)
    (h:appendStream' l s=appendStream' r t) (hl:l.length=r.length) : l=r := by
  have he: (appendStream' l s).take l.length=(appendStream' r t).take l.length := congrArg (Stream'.take l.length) h
  rw [appendTakeBoundPA c l s l.length (Nat.le_refl _),appendTakeBoundPA c r t l.length (Nat.le_of_eq hl)] at he
  exact (takeAllCF l l.length (Nat.le_refl _)).symm.trans (he.trans (takeAllCF r l.length (Nat.le_of_eq hl.symm)))
theorem mapOptReadCF {α:Type u} {β:Type v} (f:α→β) (l:List α) (i:Nat) : (l.map f).rotGetOpt i=Option.map f (l.rotGetOpt i) := by
  induction l generalizing i with
  | nil=>cases i <;> rfl
  | cons a l ih=>cases i with | zero=>rfl | succ i=>exact ih i
theorem mapTakePA (c:Cert) {α:Type u} {β:Type v} (s:Stream' α) (f:α→β) (n:Nat) : (s.take n).map f=(s.map f).take n := by
  apply basicExtOptPA (Peanlib.SeqPrefix.sShift (pc c)) (Peanlib.SeqPrefix.sZero (pc c)) (Peanlib.SeqPrefix.sLEShift (pc c)) (Peanlib.SeqPrefix.sLEUnshift (pc c)) _ _
  intro i _
  rw [mapOptReadCF,Peanlib.StreamTake.takeReadPA c,Peanlib.StreamTake.takeReadPA c]
  by_cases h:i<n
  · rw [if_pos h,if_pos h];rfl
  · rw [if_neg h,if_neg h];rfl
end Peanlib.StreamTakeFurther
