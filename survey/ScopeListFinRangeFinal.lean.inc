namespace Peanlib.ScopeListSum
universe u v
theorem sortRangeLoopLen (n:Nat) (acc:List Nat) : (List.range.loop n acc).length=n+acc.length := by
  induction n generalizing acc with
  | zero=>exact (Nat.zero_add _).symm
  | succ n ih=>exact (ih (n::acc)).trans ((Nat.add_succ n acc.length).trans (Nat.succ_add n acc.length).symm)
theorem sortRangeLoopTail (n:Nat) (acc:List Nat) (j:Nat) : (List.range.loop n acc).rotGetOpt (n+j)=acc.rotGetOpt j := by
  induction n generalizing acc j with
  | zero=>exact congrArg acc.rotGetOpt (Nat.zero_add j)
  | succ n ih=>
    change (List.range.loop n (n::acc)).rotGetOpt (n+1+j)=acc.rotGetOpt j
    exact (congrArg (List.range.loop n (n::acc)).rotGetOpt ((Nat.succ_add n j).trans (Nat.add_succ n j).symm)).trans (ih (n::acc) (j+1))
theorem sortRangeLoopOpt (n:Nat) (acc:List Nat) (i:Nat) (hi:i<n) : (List.range.loop n acc).rotGetOpt i=some i := by
  induction n generalizing acc i with
  | zero=>exact False.elim (Nat.not_lt_zero _ hi)
  | succ n ih=>
    change (List.range.loop n (n::acc)).rotGetOpt i=some i
    by_cases h:i<n
    · exact ih (n::acc) i h
    · have e:i=n:=Nat.le_antisymm (Nat.le_of_lt_succ hi) (Nat.le_of_not_gt h)
      subst i
      exact sortRangeLoopTail n (n::acc) 0
theorem sortRangeGet (n:Nat) (i:Fin (List.range n).length) : (List.range n).get i=i.val := by
  have hlen:(List.range n).length=n:=(sortRangeLoopLen n []).trans (Nat.add_zero n)
  have hi:i.val<n:=Eq.mp (congrArg (fun z=>i.val<z) hlen) i.isLt
  exact Option.some.inj ((rotGetSome _ i.val i.isLt).symm.trans (sortRangeLoopOpt n [] i.val hi))

theorem finRangeMemberBoundPA (shift:VecShift) (zero:VecZero) (n a:Nat) (hm:a∈List.range n) : a<n := by
  obtain ⟨i,e⟩:=basicMemGetPA shift zero hm
  have he:a=i.val:=e.symm.trans (sortRangeGet n i)
  have hl:(List.range n).length=n:=(sortRangeLoopLen n []).trans (Nat.add_zero n)
  exact he.symm ▸ Eq.mp (congrArg (fun k=>i.val<k) hl) i.isLt
theorem finRangeMemberBoundCF (n a:Nat) (hm:a∈List.range n) : a<n := by
  obtain ⟨i,hi,e⟩:=rotMemGet hm
  have he:a=i:=e.symm.trans (sortRangeGet n ⟨i,hi⟩)
  have hl:(List.range n).length=n:=(sortRangeLoopLen n []).trans (Nat.add_zero n)
  exact he.symm ▸ (hl ▸ hi)
theorem finRangePmapLenCF {α:Type u} {β:Type v} {p:α→Prop} (f:∀ a,p a→β) (l:List α) (h:∀ a∈l,p a) :
    (l.pmap f h).length=l.length := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact congrArg Nat.succ (ih (fun x hx=>h x (List.Mem.tail a hx)))
theorem finRangePmapReadPA {α:Type u} {β:Type v} {p:α→Prop} (unshift:VecUnshift) (f:∀ a,p a→β) (l:List α) (h:∀ a∈l,p a) (i:Nat) (hi:i<l.length) :
    (l.pmap f h).rotGetOpt i=some (f (l.get ⟨i,hi⟩) (h _ (basicGetMemPA unshift l ⟨i,hi⟩))) := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ hi)
  | cons a l ih=>
    cases i with
    | zero=>rfl
    | succ i=>exact ih (fun x hx=>h x (List.Mem.tail a hx)) i ((nLtIff _ _).mp (unshift l.length i ((nLtIff _ _).mpr hi)))
theorem finRangeOfFnPmapPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (n:Nat) (f:Fin n→α) (h:∀ a∈List.range n,a<n) :
    List.ofFn f=(List.range n).pmap (fun i hi=>f ⟨i,hi⟩) h := by
  have hl:(List.range n).length=n:=(sortRangeLoopLen n []).trans (Nat.add_zero n)
  have hr:((List.range n).pmap (fun i hi=>f ⟨i,hi⟩) h).length=n:=(finRangePmapLenCF _ _ h).trans hl
  apply basicExtGetPA shift zero _ _ ((ofFnLenCF n f).trans hr.symm)
  intro i hi hj
  have hn:i<n:=hr ▸ hj
  have hidx:i<(List.range n).length:=hl.symm ▸ hn
  have he:(⟨(List.range n).get ⟨i,hidx⟩,h _ (basicGetMemPA unshift _ ⟨i,hidx⟩)⟩:Fin n)=⟨i,hn⟩:=
    Fin.eq_of_val_eq (sortRangeGet n ⟨i,hidx⟩)
  have er:((List.range n).pmap (fun i hi=>f ⟨i,hi⟩) h).get ⟨i,hj⟩=f ⟨i,hn⟩:=
    Option.some.inj ((rotGetSome _ i hj).symm.trans ((finRangePmapReadPA unshift (fun i hi=>f ⟨i,hi⟩) _ h i hidx).trans (congrArg (fun i=>some (f i)) he)))
  exact (ofFnGetPA unshift n f i hi hn).trans er.symm
theorem finRangeOfFnIdPA (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (n:Nat) : List.ofFn (id:Fin n→Fin n)=List.finRange n :=
  ofFnPointwisePA shift unshift zero n _ _ (fun _=>rfl)
theorem finRangeOfFnMapPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (n:Nat) (f:Fin n→α) :
    List.ofFn f=(List.finRange n).map f := ofFnMapPA shift unshift zero n id f
theorem finRangeOfFnNodupPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (n:Nat) (f:Fin n→α) :
    (List.ofFn f).Nodup↔Function.Injective f := by
  have hl:=ofFnLenCF n f
  have H:=sortPairIndexPA shift unshift zero (fun a b:α=>a≠b) (List.ofFn f)
  constructor
  · intro h i j e
    have hi:i.val<(List.ofFn f).length:=hl.symm ▸ i.isLt
    have hj:j.val<(List.ofFn f).length:=hl.symm ▸ j.isLt
    have ei:=ofFnGetPA unshift n f i.val hi i.isLt
    have ej:=ofFnGetPA unshift n f j.val hj j.isLt
    have eq:(List.ofFn f).get ⟨i.val,hi⟩=(List.ofFn f).get ⟨j.val,hj⟩:=ei.trans (e.trans ej.symm)
    have hlo:¬i.val<j.val:=fun hlt=>H.mp h ⟨i.val,hi⟩ ⟨j.val,hj⟩ hlt eq
    have hhi:¬j.val<i.val:=fun hlt=>H.mp h ⟨j.val,hj⟩ ⟨i.val,hi⟩ hlt eq.symm
    exact Fin.eq_of_val_eq (Nat.le_antisymm (Nat.le_of_not_gt hhi) (Nat.le_of_not_gt hlo))
  · intro hf
    apply H.mpr
    intro i j hij e
    have hi:i.val<n:=Eq.mp (congrArg (fun k=>i.val<k) hl) i.isLt
    have hj:j.val<n:=Eq.mp (congrArg (fun k=>j.val<k) hl) j.isLt
    have eij:f ⟨i.val,hi⟩=f ⟨j.val,hj⟩:=(ofFnGetPA unshift n f i.val i.isLt hi).symm.trans (e.trans (ofFnGetPA unshift n f j.val j.isLt hj))
    exact (Nat.ne_of_lt hij) (congrArg (fun x:Fin n=>x.val) (hf eij))
theorem finRangeEquivPermPA (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (outside:BasicOutside) (leShift:BasicLEShift) (n:Nat) (σ:Equiv.Perm (Fin n)) :
    ((List.finRange n).map σ.toFun).Perm (List.finRange n) := by
  have hinj:Function.Injective σ.toFun:=fun _ _ e=>(σ.left_inv _).symm.trans ((congrArg σ.invFun e).trans (σ.left_inv _))
  have hn:(List.ofFn σ.toFun).Nodup:=(finRangeOfFnNodupPA shift unshift zero n σ.toFun).mpr hinj
  have em:=finRangeOfFnMapPA shift unshift zero n σ.toFun
  have hnodup:((List.finRange n).map σ.toFun).Nodup:=em ▸ hn
  have hsub:((List.finRange n).map σ.toFun)⊆List.finRange n:=fun {a} _=>(ofFnMemPA shift unshift zero n id a).mpr ⟨a,rfl⟩
  have hs:=subpermNodupPA shift unshift zero outside _ _ hnodup hsub
  obtain ⟨s,p,q⟩:=hs
  have hlen:s.length=(List.finRange n).length:=(permLengthCF p).trans (basicMapLengthCF σ.toFun _)
  have e:=basicSubEqLenPA leShift q hlen
  exact e ▸ p.symm
theorem finRangeEquivOfFnPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (outside:BasicOutside) (leShift:BasicLEShift) (n:Nat) (σ:Equiv.Perm (Fin n)) (f:Fin n→α) :
    (List.ofFn (f∘σ.toFun)).Perm (List.ofFn f) := by
  rw [finRangeOfFnMapPA shift unshift zero n (f∘σ.toFun),finRangeOfFnMapPA shift unshift zero n f,basicMapComposePA shift unshift zero f σ.toFun]
  exact subpermMapPermCF f (finRangeEquivPermPA shift unshift zero outside leShift n σ)
end Peanlib.ScopeListSum
