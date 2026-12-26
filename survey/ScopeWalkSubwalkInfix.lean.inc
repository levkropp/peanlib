namespace Peanlib.WalkSubwalkInfix
open SimpleGraph SimpleGraph.Walk Peanlib.WalkLength Peanlib.WalkIndex Peanlib.WalkSupport Peanlib.WalkSupportTake Peanlib.WalkDropLists Peanlib.WalkAppendLists Peanlib.WalkDecompose Peanlib.WalkSubwalkBase Peanlib.FunctionIterate
universe u
abbrev Cert := Peanlib.WalkIndex.Cert
theorem infixGetPA (c:Cert) {α:Type u} (s l t:List α) (i:Nat) (h:i<l.length) :
    ∃ hb:s.length+i<(s++l++t).length,(s++l++t).get ⟨s.length+i,hb⟩=l.get ⟨i,h⟩ := by
  have h0:s.length+i<(s++l).length:=(listAppendLengthPA c s l).symm ▸ Nat.add_lt_add_left h s.length
  have h1:(s++l).length≤(s++l++t).length:=(listAppendLengthPA c (s++l) t).symm ▸ leAddBoundCF (s++l).length t.length
  have hb:=Nat.lt_of_lt_of_le h0 h1
  exact ⟨hb,(appendReadLeftCF (s++l) t _ h0 hb).trans (appendReadRightPA c s l i h h0)⟩
theorem infixVertPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d e:V} (p:G.Walk a b) (q:G.Walk d e) (s t:List V)
    (h:s++p.support++t=q.support) (i:Nat) (hi:i≤p.length) : q.getVert (s.length+i)=p.getVert i := by
  have hp:=supportBoundPA c p i hi
  obtain ⟨h',r⟩:=infixGetPA c s p.support t i hp
  have hq:s.length+i<q.support.length:=congrArg List.length h ▸ h'
  exact (supportReverseGetPA c q _ hq).symm.trans ((listTransportReadCF q.support _ h.symm _ hq h').trans (r.trans (supportReverseGetPA c p i hp)))
theorem infixEndBoundPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d e:V} (p:G.Walk a b) (q:G.Walk d e) (s t:List V)
    (h:s++p.support++t=q.support) : s.length+p.length≤q.length := by
  obtain ⟨hb,_⟩:=infixGetPA c s p.support t p.length (supportBoundPA c p p.length (Nat.le_refl _))
  have hh:s.length+p.length<q.support.length:=congrArg List.length h ▸ hb
  have e':s.length+p.length<q.length+1:=Eq.mp (congrArg (fun k=>s.length+p.length<k) (walkSupportLengthPA (arithC c) q)) hh
  exact Nat.le_of_lt_succ e'
theorem copyLengthCF {V:Type u} {G:SimpleGraph V} {a b d e:V} (p:G.Walk a b) (h:a=d) (h':b=e) : (p.copy h h').length=p.length := by cases h;cases h';rfl
theorem takeAppendBoundaryCF {α:Type u} (l r:List α) : (l++r).take l.length=l := by
  induction l with | nil=>rfl | cons a l ih=>exact congrArg (List.cons a) ih
theorem dropAppendBoundaryCF {α:Type u} (l r:List α) : (l++r).drop l.length=r := by induction l with | nil=>rfl | cons a l ih=>exact ih
theorem subwalkOfSupportInfixPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d e:V} (p:G.Walk a b) (q:G.Walk d e)
    (h:p.support<:+:q.support) : p.IsSubwalk q := by
  obtain ⟨s,t,eq⟩:=h
  have hend:s.length+p.length≤q.length:=infixEndBoundPA c p q s t eq
  have hs:s.length≤q.length:=Nat.le_trans (leAddBoundCF s.length p.length) hend
  have ea:q.getVert s.length=a:=(infixVertPA c p q s t eq 0 (Nat.zero_le _)).trans p.getVert_zero
  have eb:q.getVert (s.length+p.length)=b:=(infixVertPA c p q s t eq p.length (Nat.le_refl _)).trans (walkEndpointPA c p p.length (Nat.le_refl _))
  let l:G.Walk d a:=(q.take s.length).copy rfl ea
  let r:G.Walk b e:=(q.drop (s.length+p.length)).copy eb rfl
  have hl:l.length=s.length:=(copyLengthCF (q.take s.length) rfl ea).trans ((walkTakeLenPA c q s.length).trans (minLeftPA c hs))
  have hls:l.support=q.support.take (s.length+1):=(supportCopyCF (q.take s.length) rfl ea).trans (supportTakePA c q s.length)
  have hlt:l.support.dropLast=s:=by
    calc
      _ = l.support.take l.length := supportDropLastTakePA c l
      _ = (q.support.take (s.length+1)).take s.length := congrArg₂ (fun l n=>l.take n) hls hl
      _ = q.support.take s.length := nestedTakeLeftCF q.support (s.length+1) s.length (Nat.le_succ _)
      _ = (s++p.support++t).take s.length := congrArg (fun l=>l.take s.length) eq.symm
      _ = (s++(p.support++t)).take s.length := congrArg (fun l=>l.take s.length) (appendAssocCF s p.support t)
      _ = s := takeAppendBoundaryCF s _
  have hrs:r.support=q.support.drop (s.length+p.length):=(supportCopyCF (q.drop (s.length+p.length)) eb rfl).trans ((supportDropPA c q _).trans (congrArg q.support.drop (minLeftPA c hend)))
  have hrt:r.support.tail=t:=by
    calc
      _ = (q.support.drop (s.length+p.length)).tail := congrArg List.tail hrs
      _ = (q.support.drop (s.length+p.length)).drop 1 := by cases (q.support.drop (s.length+p.length)) <;> rfl
      _ = q.support.drop (s.length+p.length+1) := listDropDropPA c q.support _ 1
      _ = q.support.drop (s++p.support).length := congrArg q.support.drop ((addSucc (arithC c) s.length p.length).symm.trans ((congrArg (Nat.add s.length) (walkSupportLengthPA (arithC c) p).symm).trans (listAppendLengthPA c s p.support).symm))
      _ = (s++p.support++t).drop (s++p.support).length := congrArg (fun l=>l.drop (s++p.support).length) eq.symm
      _ = t := dropAppendBoundaryCF _ _
  refine ⟨l,r,?_⟩
  apply walkExtSupportPA c
  rw [supportAppendPA c (l.append p) r,supportAppendDropLastPA c l p,hlt,hrt]
  exact eq.symm
theorem subwalkSupportIffPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d e:V} (p:G.Walk a b) (q:G.Walk d e) :
    p.IsSubwalk q↔p.support<:+:q.support :=
  ⟨supportInfixOfSubwalkPA c,subwalkOfSupportInfixPA c p q⟩
theorem singletonInfixCF {α:Type u} (a:α) (l:List α) : [a]<:+:l↔a∈l := by
  constructor
  · intro h
    exact infixSubsetCF h a (List.Mem.head [])
  · intro h
    induction h with
    | head l=>exact ⟨[],l,rfl⟩
    | tail b h ih=>
      obtain ⟨s,t,e⟩:=ih
      exact ⟨b::s,t,congrArg (List.cons b) e⟩
theorem nilSubwalkMemPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d:V} (p:G.Walk a b) :
    (Walk.nil:G.Walk d d).IsSubwalk p↔d∈p.support :=
  (subwalkSupportIffPA c (Walk.nil:G.Walk d d) p).trans (singletonInfixCF d p.support)
theorem listEqOfInfixEqLenPA (c:Cert) {α:Type u} (l r:List α) (h:l<:+:r) (hlen:l.length=r.length) : l=r := by
  obtain ⟨s,t,e⟩:=h
  have h0:(s.length+l.length)+t.length=l.length:=
    (congrArg (fun n=>n+t.length) (listAppendLengthPA c s l)).symm.trans ((listAppendLengthPA c (s++l) t).symm.trans ((congrArg List.length e).trans hlen.symm))
  have h1:l.length+(s.length+t.length)=l.length+0:=
    (addAssoc (arithC c) l.length s.length t.length).symm.trans ((congrArg (fun k=>k+t.length) (addComm (arithC c) l.length s.length)).trans h0)
  have hn:s.length+t.length=0:=addCancelCF c l.length _ _ h1
  cases s with
  | nil=>
    cases t with
    | nil=>exact (Peanlib.ScopeListSum.rotAppendNil l).symm.trans e
    | cons a t=>nomatch (addLeftZeroPA (arithC c) _).symm.trans hn
  | cons a s=>
    have hz:s.length.succ≤s.length.succ+t.length:=leAddBoundCF _ _
    exact False.elim (Nat.not_succ_le_zero _ (hn ▸ hz))
theorem subwalkAntisymmPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p q:G.Walk a b) (h:p.IsSubwalk q) (h':q.IsSubwalk p) :
    p=q := by
  have e:p.length=q.length:=Nat.le_antisymm (subwalkLengthPA c h) (subwalkLengthPA c h')
  have he:p.support.length=q.support.length:=(walkSupportLengthPA (arithC c) p).trans ((congrArg Nat.succ e).trans (walkSupportLengthPA (arithC c) q).symm)
  exact walkExtSupportPA c p q (listEqOfInfixEqLenPA c _ _ (supportInfixOfSubwalkPA c h) he)
end Peanlib.WalkSubwalkInfix
