namespace Peanlib.ScopeListSum
universe u v
def ofFnZeroIdx (n:Nat) : Fin (n+1) := ⟨0,Nat.succ_pos n⟩
theorem ofFnLoopSuccCF {α:Type u} {n:Nat} (f:Fin (n+1)→α→α) (i:Nat) (hi:i+1≤n+1) (x:α) :
    Fin.foldr.loop (n+1) f (i+1) hi x=f (ofFnZeroIdx n) (Fin.foldr.loop n (fun j=>f j.succ) i (Nat.le_of_succ_le_succ hi) x) := by
  induction i generalizing x with
  | zero=>rfl
  | succ i ih=>exact ih (Nat.le_of_lt hi) (f ⟨i+1,hi⟩ x)
theorem ofFnSuccCF {α:Type u} {n:Nat} (f:Fin (n+1)→α) :
    List.ofFn f=f (ofFnZeroIdx n)::List.ofFn (fun i:Fin n=>f i.succ) :=
  ofFnLoopSuccCF (fun i x=>f i::x) n (Nat.le_refl _) []
theorem ofFnLenCF {α:Type u} (n:Nat) (f:Fin n→α) : (List.ofFn f).length=n := by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [ofFnSuccCF];exact congrArg Nat.succ (ih _)
theorem ofFnOptPA {α:Type u} (unshift:VecUnshift) (n:Nat) (f:Fin n→α) (i:Nat) (hi:i<n) :
    (List.ofFn f).rotGetOpt i=some (f ⟨i,hi⟩) := by
  induction n generalizing i with
  | zero=>exact False.elim (Nat.not_lt_zero _ hi)
  | succ n ih=>
    rw [ofFnSuccCF]
    cases i with
    | zero=>rfl
    | succ i=>exact ih (fun j=>f j.succ) i ((nLtIff _ _).mp (unshift n i ((nLtIff _ _).mpr hi)))
theorem ofFnGetPA {α:Type u} (unshift:VecUnshift) (n:Nat) (f:Fin n→α) (i:Nat) (hi:i<(List.ofFn f).length) (hj:i<n) :
    (List.ofFn f).get ⟨i,hi⟩=f ⟨i,hj⟩ := Option.some.inj ((rotGetSome _ i hi).symm.trans (ofFnOptPA unshift n f i hj))
theorem ofFnPointwisePA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (n:Nat) (f g:Fin n→α) (h:∀ i,f i=g i) :
    List.ofFn f=List.ofFn g := by
  apply basicExtGetPA shift zero _ _ ((ofFnLenCF n f).trans (ofFnLenCF n g).symm)
  intro i hi hj
  have hn:i<n:=ofFnLenCF n f ▸ hi
  exact (ofFnGetPA unshift n f i hi hn).trans ((h ⟨i,hn⟩).trans (ofFnGetPA unshift n g i hj hn).symm)
theorem ofFnMapPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (n:Nat) (f:Fin n→α) (g:α→β) :
    List.ofFn (fun i=>g (f i))=(List.ofFn f).map g := by
  have el:((List.ofFn f).map g).length=n:=(basicMapLengthCF g _).trans (ofFnLenCF n f)
  apply basicExtGetPA shift zero _ _ ((ofFnLenCF n _).trans el.symm)
  intro i hi hj
  have hn:i<n:=el ▸ hj
  have hf:i<(List.ofFn f).length:=(ofFnLenCF n f).symm ▸ hn
  exact (ofFnGetPA unshift n _ i hi hn).trans ((congrArg g (ofFnGetPA unshift n f i hf hn).symm).trans (basicMapReadPA unshift g _ i hf hj))
theorem ofFnInversePA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) :
    List.ofFn l.get=l := by
  apply basicExtGetPA shift zero _ _ (ofFnLenCF l.length l.get)
  intro i hi hj
  exact ofFnGetPA unshift l.length l.get i hi hj
theorem ofFnMemPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (n:Nat) (f:Fin n→α) (a:α) :
    a∈List.ofFn f ↔ ∃ i:Fin n,f i=a := by
  constructor
  · intro h
    obtain ⟨i,e⟩:=basicMemGetPA shift zero h
    have hi:i.val<n:=Eq.mp (congrArg (fun z=>i.val<z) (ofFnLenCF n f)) i.isLt
    exact ⟨⟨i.val,hi⟩,(ofFnGetPA unshift n f i.val i.isLt hi).symm.trans e⟩
  · rintro ⟨i,e⟩
    have hi:i.val<(List.ofFn f).length:=(ofFnLenCF n f).symm ▸ i.isLt
    exact ((ofFnGetPA unshift n f i.val hi i.isLt).trans e) ▸ basicGetMemPA unshift _ ⟨i.val,hi⟩
theorem ofFnRepReadPA {α:Type u} (unshift:VecUnshift) (a:α) (n i:Nat) (h:i<(List.replicate n a).length) :
    (List.replicate n a).get ⟨i,h⟩=a := by
  induction n generalizing i with
  | zero=>exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih=>
    cases i with
    | zero=>rfl
    | succ i=>exact ih i ((nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr h)))
theorem ofFnConstPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (n:Nat) (a:α) :
    List.ofFn (fun _:Fin n=>a)=List.replicate n a := by
  have el: (List.replicate n a).length=n:=by induction n with | zero=>rfl | succ n ih=>exact congrArg Nat.succ ih
  apply basicExtGetPA shift zero _ _ ((ofFnLenCF n _).trans el.symm)
  intro i hi hj
  have e:=ofFnGetPA unshift n (fun _=>a) i hi (el ▸ hj)
  have er:=ofFnRepReadPA unshift a n i hj
  exact e.trans er.symm
theorem ofFnPairwisePA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (n:Nat) (f:Fin n→α) (R:α→α→Prop) :
    (List.ofFn f).Pairwise R ↔ ∀ i j:Fin n,i<j→R (f i) (f j) := by
  constructor
  · intro h i j hij
    have hi:i.val<(List.ofFn f).length:=(ofFnLenCF n f).symm ▸ i.isLt
    have hj:j.val<(List.ofFn f).length:=(ofFnLenCF n f).symm ▸ j.isLt
    exact (ofFnGetPA unshift n f i.val hi i.isLt) ▸ (ofFnGetPA unshift n f j.val hj j.isLt) ▸ ((sortPairIndexPA shift unshift zero R _).mp h ⟨i.val,hi⟩ ⟨j.val,hj⟩ hij)
  · intro h
    apply (sortPairIndexPA shift unshift zero R _).mpr
    intro i j hij
    have hi:i.val<n:=Eq.mp (congrArg (fun z=>i.val<z) (ofFnLenCF n f)) i.isLt
    have hj:j.val<n:=Eq.mp (congrArg (fun z=>j.val<z) (ofFnLenCF n f)) j.isLt
    exact (ofFnGetPA unshift n f i.val i.isLt hi).symm ▸ (ofFnGetPA unshift n f j.val j.isLt hj).symm ▸ h ⟨i.val,hi⟩ ⟨j.val,hj⟩ hij
theorem ofFnLastNonemptyCF {α:Type u} {n:Nat} (f:Fin (n+1)→α) : List.ofFn f≠[] := by
  rw [ofFnSuccCF];intro h;nomatch h
theorem ofFnLastPA {α:Type u} (unshift:VecUnshift) (_zero:VecZero) (n:Nat) (f:Fin (n+1)→α) :
    (List.ofFn f).getLast (ofFnLastNonemptyCF f)=f (Fin.last n) := by
  have hf:n<(List.ofFn f).length:=(ofFnLenCF (n+1) f).symm ▸ Nat.lt_succ_self n
  have g: (List.ofFn f).length-1=n:=congrArg (fun z=>z-1) (ofFnLenCF (n+1) f)
  have hlast:(List.ofFn f).length-1<(List.ofFn f).length:=g.symm ▸ hf
  have hn:(List.ofFn f).length-1<n+1:=Eq.mp (congrArg (fun z=>(List.ofFn f).length-1<z) (ofFnLenCF (n+1) f)) hlast
  exact (basicLastReadPA unshift (List.ofFn f) hlast).symm.trans ((ofFnGetPA unshift (n+1) f _ hlast hn).trans (congrArg f (Fin.eq_of_val_eq g)))
end Peanlib.ScopeListSum
