namespace Peanlib.WalkAppendLists
open SimpleGraph SimpleGraph.Walk Peanlib.WalkLength Peanlib.WalkIndex Peanlib.WalkSupport Peanlib.WalkSupportTake Peanlib.WalkDartIndex Peanlib.WalkDartTake Peanlib.WalkDropLists Peanlib.FunctionIterate
universe u
abbrev Cert := Peanlib.WalkIndex.Cert
theorem listAppendLengthPA (c:Cert) {α:Type u} (l r:List α) : (l++r).length=l.length+r.length := by
  induction l with
  | nil=>exact (addLeftZeroPA (arithC c) r.length).symm
  | cons a l ih=>exact (congrArg Nat.succ ih).trans (addLeftStepPA (arithC c) l.length r.length).symm
theorem listGetIndexEqCF {α:Type u} (l:List α) (i j:Nat) (h:i<l.length) (h':j<l.length) (e:i=j) :
    l.get ⟨i,h⟩=l.get ⟨j,h'⟩ :=
  congrArg (fun n:Fin l.length=>l.get n) (Fin.eq_of_val_eq e)
theorem appendReadLeftCF {α:Type u} (l r:List α) (i:Nat) (h:i<l.length) (h':i<(l++r).length) :
    (l++r).get ⟨i,h'⟩=l.get ⟨i,h⟩ := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ h)
  | cons a l ih=>
    cases i with
    | zero=>rfl
    | succ i=>exact ih i (Nat.lt_of_succ_lt_succ h) (Nat.lt_of_succ_lt_succ h')
theorem appendReadRightPA (c:Cert) {α:Type u} (l r:List α) (i:Nat) (h:i<r.length) (h':l.length+i<(l++r).length) :
    (l++r).get ⟨l.length+i,h'⟩=r.get ⟨i,h⟩ := by
  induction l with
  | nil=>
    change r.get ⟨0+i,h'⟩=r.get ⟨i,h⟩
    exact listGetIndexEqCF r _ _ h' h (addLeftZeroPA (arithC c) i)
  | cons a l ih=>
    have e:l.length.succ+i=(l.length+i).succ:=addLeftStepPA (arithC c) l.length i
    have hn:(l.length+i).succ<((a::l)++r).length:=e ▸ h'
    exact (listGetIndexEqCF ((a::l)++r) _ _ h' hn e).trans (ih (Nat.lt_of_succ_lt_succ hn))
theorem ltCancelPA (c:Cert) (n a b:Nat) (h:n+a<n+b) : a<b := by
  induction n with
  | zero=>
    exact Eq.mp (congrArg₂ (fun x y=>x<y) (addLeftZeroPA (arithC c) a) (addLeftZeroPA (arithC c) b)) h
  | succ n ih=>
    have hh:(n+a).succ<(n+b).succ:=Eq.mp (congrArg₂ (fun x y=>x<y) (addLeftStepPA (arithC c) n a) (addLeftStepPA (arithC c) n b)) h
    exact ih (Nat.lt_of_succ_lt_succ hh)
theorem dropLastTakeCF {α:Type u} (l:List α) : l.dropLast=l.take (l.length-1) := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    cases l with
    | nil=>rfl
    | cons b l=>exact congrArg (List.cons a) ih
theorem supportDropLastTakePA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) :
    p.support.dropLast=p.support.take p.length := by
  rw [dropLastTakeCF,walkSupportLengthPA (arithC c) p]
  exact congrArg p.support.take ((subSuccPA c p.length 0).trans (Nat.sub_zero p.length))
theorem supportDropLastLengthPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) :
    p.support.dropLast.length=p.length := by
  rw [supportDropLastTakePA c p,listTakeLenPA c,walkSupportLengthPA (arithC c) p]
  exact minLeftPA c (Nat.le_succ _)
theorem listTransportReadCF {α:Type u} (l r:List α) (e:l=r) (i:Nat) (h:i<l.length) (h':i<r.length) :
    l.get ⟨i,h⟩=r.get ⟨i,h'⟩ := by cases e;rfl
theorem supportDropLastReadPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (i:Nat) (h:i<p.support.dropLast.length) :
    p.support.dropLast.get ⟨i,h⟩=p.getVert i := by
  have hi:i<p.length:=supportDropLastLengthPA c p ▸ h
  have ht:i<(p.support.take p.length).length:=congrArg List.length (supportDropLastTakePA c p) ▸ h
  have hs:=supportBoundPA c p i (Nat.le_of_lt hi)
  exact (listTransportReadCF _ _ (supportDropLastTakePA c p) i h ht).trans
    ((listTakeGetCF p.support p.length i ht hs).trans (supportReverseGetPA c p i hs))
theorem supportDropLastConcatPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) :
    p.support.dropLast++[v]=p.support := by
  have le:(p.support.dropLast++[v]).length=p.support.length:=
    (listAppendLengthPA c _ _).trans ((congrArg Nat.succ (supportDropLastLengthPA c p)).trans (walkSupportLengthPA (arithC c) p).symm)
  apply listExtGetCF _ _ le
  intro i h h'
  by_cases hi:i<p.length
  · have hd:i<p.support.dropLast.length:=(supportDropLastLengthPA c p).symm ▸ hi
    exact (appendReadLeftCF _ [v] i hd h).trans ((supportDropLastReadPA c p i hd).trans (supportReverseGetPA c p i h').symm)
  · have he:i=p.length:=Nat.le_antisymm (Nat.le_of_lt_succ (Eq.mp (congrArg (fun k=>i<k) (walkSupportLengthPA (arithC c) p)) h')) (Nat.le_of_not_gt hi)
    have e:p.support.dropLast.length+0=i:=(addZero (arithC c) _).trans ((supportDropLastLengthPA c p).trans he.symm)
    have hh:p.support.dropLast.length+0<(p.support.dropLast++[v]).length:=e.symm ▸ h
    exact (listGetIndexEqCF _ _ _ h hh e.symm).trans ((appendReadRightPA c _ [v] 0 (Nat.zero_lt_succ _) hh).trans
      ((walkEndpointPA c p i (Nat.le_of_eq he.symm)).symm.trans (supportReverseGetPA c p i h').symm))
theorem supportAppendDropLastPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v w:V} (p:G.Walk u v) (q:G.Walk v w) :
    (p.append q).support=p.support.dropLast++q.support := by
  have len:(p.append q).support.length=(p.support.dropLast++q.support).length:=by
    calc
      _ = (p.append q).length+1 := walkSupportLengthPA (arithC c) _
      _ = p.length+q.length+1 := congrArg Nat.succ (walkAppendLengthPA (arithC c) p q)
      _ = p.length+(q.length+1) := (addSucc (arithC c) p.length q.length).symm
      _ = p.support.dropLast.length+q.support.length := congrArg₂ Nat.add (supportDropLastLengthPA c p).symm (walkSupportLengthPA (arithC c) q).symm
      _ = _ := (listAppendLengthPA c _ _).symm
  apply listExtGetCF _ _ len
  intro i h h'
  by_cases hi:i<p.length
  · have hp:i<p.support.dropLast.length:=(supportDropLastLengthPA c p).symm ▸ hi
    have e:(p.append q).getVert i=p.getVert i:=(walkAppendVertPA c p q i).trans (if_pos hi)
    exact (supportReverseGetPA c _ _ h).trans (e.trans ((supportDropLastReadPA c p i hp).symm.trans (appendReadLeftCF _ _ i hp h').symm))
  · let k:=i-p.length
    have e:p.length+k=i:=itSubAddPA (subC c) (Nat.le_of_not_gt hi)
    have hh:i<p.support.dropLast.length+q.support.length:=listAppendLengthPA c _ _ ▸ h'
    have he:p.support.dropLast.length+k=i:=(congrArg (fun a=>a+k) (supportDropLastLengthPA c p)).trans e
    have hk:k<q.support.length:=ltCancelPA c p.support.dropLast.length k _ (he.symm ▸ hh)
    have hr:p.support.dropLast.length+k<(p.support.dropLast++q.support).length:=he.symm ▸ h'
    have er:(p.append q).getVert i=q.getVert k:=(walkAppendVertPA c p q i).trans (if_neg hi)
    calc
      _ = (p.append q).getVert i := supportReverseGetPA c _ _ h
      _ = q.getVert k := er
      _ = q.support.get ⟨k,hk⟩ := (supportReverseGetPA c q k hk).symm
      _ = (p.support.dropLast++q.support).get ⟨p.support.dropLast.length+k,hr⟩ := (appendReadRightPA c _ _ k hk hr).symm
      _ = _ := listGetIndexEqCF _ _ _ hr h' he
theorem supportHeadTailCF {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) : p.support=u::p.support.tail := by cases p <;> rfl
theorem appendAssocCF {α:Type u} (a b d:List α) : (a++b)++d=a++(b++d) := by
  induction a with
  | nil=>rfl
  | cons x a ih=>exact congrArg (List.cons x) ih
theorem supportAppendPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v w:V} (p:G.Walk u v) (q:G.Walk v w) :
    (p.append q).support=p.support++q.support.tail := by
  calc
    _ = p.support.dropLast++q.support := supportAppendDropLastPA c p q
    _ = p.support.dropLast++([v]++q.support.tail) := congrArg (List.append p.support.dropLast) (supportHeadTailCF q)
    _ = (p.support.dropLast++[v])++q.support.tail := (appendAssocCF _ _ _).symm
    _ = p.support++q.support.tail := congrArg (fun l=>l++q.support.tail) (supportDropLastConcatPA c p)
end Peanlib.WalkAppendLists
