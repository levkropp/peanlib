namespace Peanlib.WalkSubwalkClosure
open SimpleGraph SimpleGraph.Walk Peanlib.WalkLength Peanlib.WalkIndex Peanlib.WalkSupport Peanlib.WalkSupportTake Peanlib.WalkDropLists Peanlib.WalkAppendLists Peanlib.WalkAppendDarts Peanlib.WalkDecompose Peanlib.WalkSubwalkBase Peanlib.WalkSubwalkInfix Peanlib.WalkBasicFinite Peanlib.WalkMapFinite Peanlib.WalkNilIndex Peanlib.WalkSupportRelations Peanlib.FunctionIterate Peanlib.ScopeListSum
universe u
abbrev Cert := Peanlib.WalkIndex.Cert
theorem subwalkReflPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) : p.IsSubwalk p :=
  ⟨Walk.nil,Walk.nil,(walkAppendNilPA c p).symm⟩
theorem subwalkNilStartPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) :
    (Walk.nil:G.Walk a a).IsSubwalk p :=
  (nilSubwalkMemPA c p).mpr (walkStartMemPA c p)
theorem subwalkNilEndPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) :
    (Walk.nil:G.Walk b b).IsSubwalk p :=
  (nilSubwalkMemPA c p).mpr (walkEndMemPA c p)
theorem infixConsCF {α:Type u} {l r:List α} (h:l<:+:r) (a:α) : l<:+:(a::r) := by
  obtain ⟨s,t,e⟩:=h
  exact ⟨a::s,t,congrArg (List.cons a) e⟩
theorem infixAppendCF {α:Type u} {l r:List α} (h:l<:+:r) (s:List α) : l<:+:(r++s) := by
  obtain ⟨a,b,e⟩:=h
  exact ⟨a,b++s,(appendAssocCF _ _ _).symm.trans (congrArg (fun l=>l++s) e)⟩
theorem subwalkConsPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d e f:V} {p:G.Walk a b} {q:G.Walk d e}
    (hp:p.IsSubwalk q) (h:G.Adj f d) : p.IsSubwalk (Walk.cons h q) :=
  subwalkOfSupportInfixPA c p _ (infixConsCF (supportInfixOfSubwalkPA c hp) f)
theorem subwalkConcatPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d e f:V} {p:G.Walk a b} {q:G.Walk d e}
    (hp:p.IsSubwalk q) (h:G.Adj e f) : p.IsSubwalk (q.concat h) :=
  subwalkOfSupportInfixPA c p _ (Eq.mpr (congrArg (fun r=>p.support<:+:r) (supportAppendPA c q (Walk.cons h Walk.nil))) (infixAppendCF (supportInfixOfSubwalkPA c hp) [f]))
theorem infixTransCF {α:Type u} {l r t:List α} (h:l<:+:r) (h':r<:+:t) : l<:+:t := by
  obtain ⟨a,b,e⟩:=h
  obtain ⟨d,f,e'⟩:=h'
  refine ⟨d++a,b++f,?_⟩
  calc
    _=((d++a)++l)++b++f:=(appendAssocCF _ b f).symm
    _=(d++(a++l))++b++f:=congrArg (fun z=>z++b++f) (appendAssocCF d a l)
    _=(d++((a++l)++b))++f:=congrArg (fun z=>z++f) (appendAssocCF d (a++l) b)
    _=(d++r)++f:=congrArg (fun z=>(d++z)++f) e
    _=_:=e' 
theorem subwalkTransPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d e f g:V} {p:G.Walk a b} {q:G.Walk d e} {r:G.Walk f g}
    (h:p.IsSubwalk q) (h':q.IsSubwalk r) : p.IsSubwalk r :=
  subwalkOfSupportInfixPA c p r (infixTransCF (supportInfixOfSubwalkPA c h) (supportInfixOfSubwalkPA c h'))
theorem singletonMemCF {α:Type u} {a b:α} (h:a∈[b]) : a=b := by cases h with | head=>rfl | tail _ h=>cases h
theorem subwalkToNilPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d:V} (p:G.Walk a b) :
    p.IsSubwalk (Walk.nil:G.Walk d d)↔∃ (ha:d=a) (hb:d=b),p=Walk.nil.copy ha hb := by
  constructor
  · intro h
    have h1:d=a:=(singletonMemCF (supportSubsetSubwalkPA c h a (walkStartMemPA c p))).symm
    have h2:d=b:=(singletonMemCF (supportSubsetSubwalkPA c h b (walkEndMemPA c p))).symm
    have hp:p.Nil:=(lenNilCF p).mp (Nat.eq_zero_of_le_zero (subwalkLengthPA c h))
    cases h1;cases h2;cases hp
    exact ⟨rfl,rfl,rfl⟩
  · intro h
    obtain ⟨ha,hb,e⟩:=h
    cases ha;cases hb;cases e
    exact subwalkReflPA c Walk.nil
theorem nilSubwalkAppendPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b x:V} (p:G.Walk a b) :
    (Walk.nil:G.Walk x x).IsSubwalk p↔∃ (l:G.Walk a x) (r:G.Walk x b),p=l.append r := by
  constructor
  · intro h
    obtain ⟨l,r,e⟩:=h
    exact ⟨l,r,e.trans (congrArg (fun t=>t.append r) (walkAppendNilPA c l))⟩
  · intro h
    obtain ⟨l,r,e⟩:=h
    exact ⟨l,r,e.trans (congrArg (fun t=>t.append r) (walkAppendNilPA c l).symm)⟩
theorem subwalkOfAppendLeftPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d:V} {p:G.Walk a b} {q:G.Walk b d} {r:G.Walk a d}
    (h:r=p.append q) : p.IsSubwalk r := by
  apply subwalkOfSupportInfixPA c
  exact ⟨[],q.support.tail,(supportAppendPA c p q).symm.trans (congrArg Walk.support h.symm)⟩
theorem subwalkOfAppendRightPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d:V} {p:G.Walk a b} {q:G.Walk b d} {r:G.Walk a d}
    (h:r=p.append q) : q.IsSubwalk r :=
  ⟨p,Walk.nil,h.trans (walkAppendNilPA c (p.append q)).symm⟩
theorem subwalkMapPA (c:Cert) {V:Type u} {G H:SimpleGraph V} {a b d e:V} {p:G.Walk a b} {q:G.Walk d e}
    (h:p.IsSubwalk q) (f:G→g H) : (p.map f).IsSubwalk (q.map f) := by
  apply subwalkOfSupportInfixPA c
  obtain ⟨s,t,he⟩:=supportInfixOfSubwalkPA c h
  refine ⟨s.map f,t.map f,?_⟩
  calc
    _=(s.map f++p.support.map f)++t.map f:=congrArg (fun l=>(s.map f++l)++t.map f) (supportMapPA c f p)
    _=(s++p.support).map f++t.map f:=congrArg (fun l=>l++t.map f) (mapAppendCF f s p.support).symm
    _=(s++p.support++t).map f:=(mapAppendCF f _ _).symm
    _=q.support.map f:=congrArg (List.map f) he
    _=_:=(supportMapPA c f q).symm
theorem subwalkCopyPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d e a' b' d' e':V} {p:G.Walk a b} {q:G.Walk d e}
    (h:p.IsSubwalk q) (ha:a=a') (hb:b=b') (hd:d=d') (he:e=e') :
    (p.copy ha hb).IsSubwalk (q.copy hd he) := by
  cases ha;cases hb;cases hd;cases he
  exact (subwalkSupportIffPA c p q).mpr (supportInfixOfSubwalkPA c h)
theorem minMonoIndexPA (c:Cert) (a b k:Nat) (h:a≤b) : min a k≤min b k := by
  cases Nat.le_total b k with
  | inl hh=>exact Eq.mpr (congrArg (fun x=>min a k≤x) (minLeftPA c hh)) (Nat.le_trans (minLeLeftPA c a k) h)
  | inr hh=>exact Eq.mpr (congrArg (fun x=>min a k≤x) (minRightPA c hh)) (minLeRightPA c a k)
theorem subwalkNestedTakePA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (n k:Nat) (h:n≤k) :
    (p.take n).IsSubwalk (p.take k) := by
  apply subwalkOfSupportInfixPA c
  refine ⟨[],(p.take k).support.drop (n+1),?_⟩
  have e:((p.take k).support).take (n+1)=(p.take n).support:=
    (congrArg (fun l=>l.take (n+1)) (supportTakePA c p k)).trans ((nestedTakeLeftCF _ _ _ (Nat.succ_le_succ h)).trans (supportTakePA c p n).symm)
  exact (congrArg (fun l=>l++(p.take k).support.drop (n+1)) e.symm).trans (listTakeDropCF _ _)
theorem subwalkNestedDropPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (n k:Nat) (h:n≤k) :
    (p.drop k).IsSubwalk (p.drop n) := by
  apply subwalkOfSupportInfixPA c
  let m:=min n p.length
  let j:=min k p.length
  let r:=(p.drop n).support
  have hj:m≤j:=minMonoIndexPA c n k p.length h
  have e:r.drop (j-m)=(p.drop k).support:=
    (congrArg (fun l=>l.drop (j-m)) (supportDropPA c p n)).trans ((listDropDropPA c _ _ _).trans ((congrArg p.support.drop (itSubAddPA (subC c) hj)).trans (supportDropPA c p k).symm))
  refine ⟨r.take (j-m),[],?_⟩
  exact (rotAppendNil (r.take (j-m)++(p.drop k).support)).trans ((congrArg (List.append (r.take (j-m))) e.symm).trans (listTakeDropCF r (j-m)))
end Peanlib.WalkSubwalkClosure
