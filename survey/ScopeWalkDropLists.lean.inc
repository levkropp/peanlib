namespace Peanlib.WalkDropLists
open SimpleGraph SimpleGraph.Walk Peanlib.WalkLength Peanlib.WalkIndex Peanlib.WalkSupport Peanlib.WalkSupportTake Peanlib.WalkDartIndex Peanlib.WalkDartTake Peanlib.FunctionIterate
universe u
abbrev Cert := Peanlib.WalkIndex.Cert
theorem listDropLenPA (c:Cert) {α:Type u} (l:List α) (n:Nat) : (l.drop n).length=l.length-n := by
  induction l generalizing n with
  | nil=>cases n <;> exact (itSubZeroPA (subC c) (Nat.zero_le _)).symm
  | cons a l ih=>
    cases n with
    | zero=>rfl
    | succ n=>exact (ih n).trans (subSuccPA c l.length n).symm
theorem listDropGetPA (c:Cert) {α:Type u} (l:List α) (n i:Nat) (h:i<(l.drop n).length) (h':n+i<l.length) :
    (l.drop n).get ⟨i,h⟩=l.get ⟨n+i,h'⟩ := by
  induction l generalizing n i with
  | nil=>exact False.elim (Nat.not_lt_zero _ h')
  | cons a l ih=>
    cases n with
    | zero=>
      have e:0+i=i:=addLeftZeroPA (arithC c) i
      change (a::l).get ⟨i,h⟩=(a::l).get ⟨0+i,h'⟩
      exact congrArg (fun j:Fin (a::l).length=>(a::l).get j) (Fin.eq_of_val_eq e.symm)
    | succ n=>
      have e:n.succ+i=(n+i).succ:=addLeftStepPA (arithC c) n i
      have hn:(n+i).succ<(a::l).length:=e ▸ h'
      have hl:n+i<l.length:=Nat.lt_of_succ_lt_succ hn
      exact (ih n i h hl).trans (by
        change (a::l).get ⟨(n+i)+1,Nat.succ_lt_succ hl⟩=(a::l).get ⟨n.succ+i,h'⟩
        apply congrArg (fun j:Fin (a::l).length=>(a::l).get j)
        apply Fin.eq_of_val_eq
        exact e.symm)
theorem leAddBoundCF (a b:Nat) : a≤a+b := by
  induction b with
  | zero=>exact Nat.le_refl _
  | succ b ih=>exact Nat.le_trans ih (Nat.le_succ _)
theorem subBySumPA (c:Cert) (a b x:Nat) (e:b+x=a) : a-b=x := by
  have h:b≤a:=e ▸ leAddBoundCF b x
  exact addCancelCF c b _ _ ((itSubAddPA (subC c) h).trans e.symm)
theorem supportDropArithPA (c:Cert) (n l:Nat) : l-n+1=(l+1)-min n l := by
  cases Nat.le_total n l with
  | inl h=>
    have he:n+(l-n+1)=l+1:=(addSucc (arithC c) n (l-n)).trans (congrArg Nat.succ (itSubAddPA (subC c) h))
    rw [minLeftPA c h]
    exact (subBySumPA c _ _ _ he).symm
  | inr h=>
    rw [minRightPA c h,itSubZeroPA (subC c) h]
    exact (subBySumPA c (l+1) l 1 rfl).symm
theorem supportDropLenPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (n:Nat) :
    (p.drop n).support.length=(p.support.drop (min n p.length)).length := by
  calc
    _ = (p.drop n).length+1 := walkSupportLengthPA (arithC c) _
    _ = p.length-n+1 := congrArg Nat.succ (walkDropLenPA c p n)
    _ = (p.length+1)-min n p.length := supportDropArithPA c n p.length
    _ = p.support.length-min n p.length:=congrArg (fun k=>k-min n p.length) (walkSupportLengthPA (arithC c) p).symm
    _ = _ := (listDropLenPA c p.support _).symm
theorem sumLessOfSubPA (c:Cert) (n i l:Nat) (h:i<l-n) : n+i<l := by
  have hn:n≤l:=by
    cases Nat.le_total n l with
    | inl h=>exact h
    | inr h'=>have e:=itSubZeroPA (subC c) h';rw [e] at h;exact False.elim (Nat.not_lt_zero _ h)
  have e:=itSubAddPA (subC c) hn
  have hp:n+i<n+(l-n):=Nat.add_lt_add_left h n
  exact e ▸ hp
theorem supportDropPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (n:Nat) :
    (p.drop n).support=p.support.drop (min n p.length) := by
  apply listExtGetCF _ _ (supportDropLenPA c p n)
  intro i h h'
  have hi:i<p.support.length-min n p.length:=listDropLenPA c p.support _ ▸ h'
  have hb:min n p.length+i<p.support.length:=sumLessOfSubPA c _ i _ hi
  have hb':min n p.length+i≤p.length:=Nat.le_of_lt_succ (Eq.mp (congrArg (fun k=>min n p.length+i<k) (walkSupportLengthPA (arithC c) p)) hb)
  have e:p.getVert (n+i)=p.getVert (min n p.length+i):=by
    cases Nat.le_total n p.length with
    | inl h=>rw [minLeftPA c h]
    | inr h=>
      rw [minRightPA c h]
      exact (walkEndpointPA c p _ (Nat.le_trans h (leAddBoundCF n i))).trans (walkEndpointPA c p _ (leAddBoundCF p.length i)).symm
  calc
    _ = (p.drop n).getVert i := supportReverseGetPA c _ _ h
    _ = p.getVert (n+i) := walkDropVertPA c p n i
    _ = p.getVert (min n p.length+i) := e
    _ = p.support.get ⟨min n p.length+i,hb⟩ := supportGetPA c p _ hb'
    _ = _ := (listDropGetPA c p.support _ i h' hb).symm
theorem dartsDropLenPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (n:Nat) :
    (p.drop n).darts.length=(p.darts.drop n).length := by
  calc
    _ = (p.drop n).length := walkDartsLengthPA (arithC c) _
    _ = p.length-n := walkDropLenPA c p n
    _ = p.darts.length-n := congrArg (fun x=>x-n) (walkDartsLengthPA (arithC c) p).symm
    _ = _ := (listDropLenPA c p.darts n).symm
theorem edgesDropLenPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (n:Nat) :
    (p.drop n).edges.length=(p.edges.drop n).length := by
  calc
    _ = (p.drop n).length := walkEdgesLengthPA (arithC c) _
    _ = p.length-n := walkDropLenPA c p n
    _ = p.edges.length-n := congrArg (fun x=>x-n) (walkEdgesLengthPA (arithC c) p).symm
    _ = _ := (listDropLenPA c p.edges n).symm
theorem dartsDropPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (n:Nat) :
    (p.drop n).darts=p.darts.drop n := by
  apply listExtGetCF _ _ (dartsDropLenPA c p n)
  intro i h h'
  have hi:i<p.darts.length-n:=listDropLenPA c p.darts n ▸ h'
  have hd:n+i<p.darts.length:=sumLessOfSubPA c n i _ hi
  have e0:=walkDropVertPA c p n i
  have e1:=walkDropVertPA c p n (i+1)
  have ql:=dartGetPA c (p.drop n) i h
  have qr:=dartGetPA c p (n+i) hd
  have q:=listDropGetPA c p.darts n i h' hd
  apply dartEqCF
  · exact (congrArg (fun d:G.Dart=>d.fst) ql).trans (e0.trans ((congrArg (fun d:G.Dart=>d.fst) qr).symm.trans (congrArg (fun d:G.Dart=>d.fst) q).symm))
  · exact (congrArg (fun d:G.Dart=>d.snd) ql).trans (e1.trans ((congrArg (fun d:G.Dart=>d.snd) qr).symm.trans (congrArg (fun d:G.Dart=>d.snd) q).symm))
theorem edgesDropPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (n:Nat) :
    (p.drop n).edges=p.edges.drop n := by
  apply listExtGetCF _ _ (edgesDropLenPA c p n)
  intro i h h'
  have hi:i<p.edges.length-n:=listDropLenPA c p.edges n ▸ h'
  have he:n+i<p.edges.length:=sumLessOfSubPA c n i _ hi
  have e0:=walkDropVertPA c p n i
  have e1:=walkDropVertPA c p n (i+1)
  calc
    _ = s((p.drop n).getVert i,(p.drop n).getVert (i+1)) := edgeGetPA c (p.drop n) i h
    _ = s(p.getVert (n+i),p.getVert (n+i+1)) := congrArg₂ (fun a b=>s(a,b)) e0 e1
    _ = p.edges.get ⟨n+i,he⟩ := (edgeGetPA c p (n+i) he).symm
    _ = _ := (listDropGetPA c p.edges n i h' he).symm
end Peanlib.WalkDropLists
