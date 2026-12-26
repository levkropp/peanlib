namespace Peanlib.WalkDartInfix
open SimpleGraph SimpleGraph.Walk Peanlib.WalkLength Peanlib.WalkIndex Peanlib.WalkSupport Peanlib.WalkSupportTake Peanlib.WalkDartIndex Peanlib.WalkDropLists Peanlib.WalkAppendLists Peanlib.WalkDecompose Peanlib.WalkSubwalkBase Peanlib.WalkSubwalkInfix Peanlib.WalkEndDarts Peanlib.WalkNilIndex Peanlib.FunctionIterate
universe u
abbrev Cert := Peanlib.WalkIndex.Cert
theorem leCancelPA (c:Cert) (n a b:Nat) (h:n+a≤n+b) : a≤b := by
  induction n with
  | zero=>exact Eq.mp (congrArg₂ (fun x y=>x≤y) (addLeftZeroPA (arithC c) a) (addLeftZeroPA (arithC c) b)) h
  | succ n ih=>
    have hh:(n+a).succ≤(n+b).succ:=Eq.mp (congrArg₂ (fun x y=>x≤y) (addLeftStepPA (arithC c) n a) (addLeftStepPA (arithC c) n b)) h
    exact ih (Nat.le_of_succ_le_succ hh)
theorem dartInfixBoundPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d e:V} (p:G.Walk a b) (q:G.Walk d e) (s t:List G.Dart)
    (h:s++p.darts++t=q.darts) : s.length+p.length≤q.length := by
  have eq:q.length=s.length+p.length+t.length:=by
    calc
      _ = q.darts.length := (walkDartsLengthPA (arithC c) q).symm
      _ = (s++p.darts++t).length := congrArg List.length h.symm
      _ = (s++p.darts).length+t.length := listAppendLengthPA c _ _
      _ = (s.length+p.darts.length)+t.length := congrArg (fun x=>x+t.length) (listAppendLengthPA c s p.darts)
      _ = _ := congrArg (fun x=>s.length+x+t.length) (walkDartsLengthPA (arithC c) p)
  exact eq.symm ▸ leAddBoundCF (s.length+p.length) t.length
theorem dartInfixReadPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d e:V} (p:G.Walk a b) (q:G.Walk d e) (s t:List G.Dart)
    (h:s++p.darts++t=q.darts) (i:Nat) (hi:i<p.length) :
    q.getVert (s.length+i)=p.getVert i∧q.getVert (s.length+i+1)=p.getVert (i+1) := by
  have hp:i<p.darts.length:=(walkDartsLengthPA (arithC c) p).symm ▸ hi
  obtain ⟨hb,hr⟩:=infixGetPA c s p.darts t i hp
  have hq:s.length+i<q.darts.length:=congrArg List.length h ▸ hb
  have r:=(listTransportReadCF q.darts _ h.symm _ hq hb).trans hr
  have dl:=dartGetPA c q (s.length+i) hq
  have dr:=dartGetPA c p i hp
  have ee:=dl.symm.trans (r.trans dr)
  exact ⟨congrArg (fun d:G.Dart=>d.fst) ee,congrArg (fun d:G.Dart=>d.snd) ee⟩
theorem dartInfixVertPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d e:V} (p:G.Walk a b) (q:G.Walk d e) (s t:List G.Dart)
    (h:s++p.darts++t=q.darts) (hnil:¬p.Nil) (i:Nat) (hi:i≤p.length) :
    q.getVert (s.length+i)=p.getVert i := by
  by_cases hlt:i<p.length
  · exact (dartInfixReadPA c p q s t h i hlt).1
  · have eq:i=p.length:=Nat.le_antisymm hi (Nat.le_of_not_gt hlt)
    subst i
    have e:=predAddOnePA c p.length (positiveLenCF p hnil)
    have hlt:=predLtPA c p.length (positiveLenCF p hnil)
    have r:=(dartInfixReadPA c p q s t h (p.length-1) hlt).2
    have ee:s.length+(p.length-1)+1=s.length+p.length:=(addSucc (arithC c) s.length (p.length-1)).symm.trans (congrArg (Nat.add s.length) e)
    exact (congrArg q.getVert ee).symm.trans (r.trans (congrArg p.getVert e))
theorem dartInfixSupportPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d e:V} (p:G.Walk a b) (q:G.Walk d e) (s t:List G.Dart)
    (h:s++p.darts++t=q.darts) (hnil:¬p.Nil) : p.support<:+:q.support := by
  let k:=s.length
  let l:=p.support.length
  have hbound:k+l≤q.support.length:=by
    change s.length+p.support.length≤q.support.length
    rw [walkSupportLengthPA (arithC c) p,walkSupportLengthPA (arithC c) q,addSucc (arithC c)]
    exact Nat.succ_le_succ (dartInfixBoundPA c p q s t h)
  have hk:k≤q.support.length:=Nat.le_trans (leAddBoundCF k l) hbound
  have e:k+(q.support.length-k)=q.support.length:=itSubAddPA (subC c) hk
  have hl:l≤q.support.length-k:=leCancelPA c k l _ (e.symm ▸ hbound)
  have len:((q.support.drop k).take l).length=p.support.length:=by
    rw [listTakeLenPA c,listDropLenPA c,minLeftPA c hl]
  have hm:(q.support.drop k).take l=p.support:=by
    apply listExtGetCF _ _ len
    intro i h0 h1
    have hd:i<(q.support.drop k).length:=Nat.lt_of_lt_of_le h1 ((listDropLenPA c q.support k).symm ▸ hl)
    have hsum:k+i<q.support.length:=sumLessOfSubPA c k i _ (listDropLenPA c q.support k ▸ hd)
    have hp:i≤p.length:=Nat.le_of_lt_succ (Eq.mp (congrArg (fun n=>i<n) (walkSupportLengthPA (arithC c) p)) h1)
    calc
      _ = (q.support.drop k).get ⟨i,hd⟩ := listTakeGetCF (q.support.drop k) l i h0 hd
      _ = q.support.get ⟨k+i,hsum⟩ := listDropGetPA c q.support k i hd hsum
      _ = q.getVert (k+i) := supportReverseGetPA c q _ hsum
      _ = p.getVert i := dartInfixVertPA c p q s t h hnil i hp
      _ = _ := (supportReverseGetPA c p i h1).symm
  refine ⟨q.support.take k,q.support.drop (k+l),?_⟩
  calc
    _ = q.support.take k++(p.support++q.support.drop (k+l)) := appendAssocCF _ _ _
    _ = q.support.take k++((q.support.drop k).take l++(q.support.drop k).drop l) := congrArg₂ (fun a b=>q.support.take k++(a++b)) hm.symm (listDropDropPA c q.support k l).symm
    _ = q.support.take k++q.support.drop k := congrArg (List.append (q.support.take k)) (listTakeDropCF (q.support.drop k) l)
    _ = _ := listTakeDropCF q.support k
theorem dartSubwalkIffPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d e:V} {p:G.Walk a b} {q:G.Walk d e} (h:¬p.Nil) :
    p.IsSubwalk q↔p.darts<:+:q.darts :=
  ⟨dartsInfixOfSubwalkPA c,fun ⟨s,t,eq⟩=>subwalkOfSupportInfixPA c p q (dartInfixSupportPA c p q s t eq h)⟩
theorem oneWalkSubwalkPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d e:V} (p:G.Walk a b) (h:G.Adj d e) :
    h.toWalk.IsSubwalk p↔(⟨(d,e),h⟩:G.Dart)∈p.darts := by
  have hn:¬h.toWalk.Nil:=fun hn=>nomatch hn
  have he:=dartSubwalkIffPA c (p:=h.toWalk) (q:=p) hn
  change h.toWalk.IsSubwalk p↔[⟨(d,e),h⟩]<:+:p.darts at he
  exact he.trans (singletonInfixCF ⟨(d,e),h⟩ p.darts)
theorem supportPairAdjPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d e:V} (p:G.Walk a b) (h:[d,e]<:+:p.support) : G.Adj d e := by
  obtain ⟨l,r,h⟩:=h
  obtain ⟨h0,e0⟩:=infixGetPA c l [d,e] r 0 (Nat.zero_lt_succ _)
  obtain ⟨h1,e1⟩:=infixGetPA c l [d,e] r 1 (Nat.succ_lt_succ (Nat.zero_lt_succ _))
  have hq0:l.length<p.support.length:=congrArg List.length h ▸ h0
  have hq1:l.length+1<p.support.length:=congrArg List.length h ▸ h1
  have hp:l.length<p.length:=Nat.le_of_lt_succ (Eq.mp (congrArg (fun k=>l.length+1<k) (walkSupportLengthPA (arithC c) p)) hq1)
  have r0:p.getVert l.length=d:=(supportReverseGetPA c p _ hq0).symm.trans ((listTransportReadCF p.support _ h.symm _ hq0 h0).trans e0)
  have r1:p.getVert (l.length+1)=e:=(supportReverseGetPA c p _ hq1).symm.trans ((listTransportReadCF p.support _ h.symm _ hq1 h1).trans e1)
  exact Eq.mp (congrArg₂ G.Adj r0 r1) (getVertAdjPA c p l.length hp)
end Peanlib.WalkDartInfix
