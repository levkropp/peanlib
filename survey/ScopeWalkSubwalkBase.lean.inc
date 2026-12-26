namespace Peanlib.WalkSubwalkBase
open SimpleGraph SimpleGraph.Walk Peanlib.WalkLength Peanlib.WalkIndex Peanlib.WalkSupport Peanlib.WalkSupportTake Peanlib.WalkDropLists Peanlib.WalkAppendLists Peanlib.WalkAppendDarts Peanlib.WalkDecompose Peanlib.WalkSupportRelations Peanlib.FunctionIterate
universe u
abbrev Cert := Peanlib.WalkIndex.Cert
theorem walkAppendNilPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) : p.append Walk.nil=p := by
  apply walkExtSupportPA c
  rw [supportAppendPA c]
  exact Peanlib.ScopeListSum.rotAppendNil p.support
theorem subwalkLengthPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d e:V} {p:G.Walk a b} {q:G.Walk d e} (h:p.IsSubwalk q) :
    p.length≤q.length := by
  obtain ⟨l,r,e⟩:=h
  have he:q.length=(l.length+p.length)+r.length:=(congrArg Walk.length e).trans ((walkAppendLengthPA (arithC c) _ r).trans (congrArg (fun n=>n+r.length) (walkAppendLengthPA (arithC c) l p)))
  have hh:p.length≤l.length+p.length:=(addComm (arithC c) p.length l.length) ▸ leAddBoundCF p.length l.length
  exact he.symm ▸ Nat.le_trans hh (leAddBoundCF _ r.length)
theorem subwalkTakePA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (n:Nat) :
    (p.take n).IsSubwalk p :=
  ⟨Walk.nil,p.drop n,(appendTakeDropWalkPA c p n).symm⟩
theorem subwalkDropPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (n:Nat) :
    (p.drop n).IsSubwalk p :=
  ⟨p.take n,Walk.nil,(appendTakeDropWalkPA c p n).symm.trans (walkAppendNilPA c _).symm⟩
theorem supportInfixOfSubwalkPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d e:V} {p:G.Walk a b} {q:G.Walk d e} (h:p.IsSubwalk q) :
    p.support <:+: q.support := by
  obtain ⟨l,r,eq⟩:=h
  refine ⟨l.support.dropLast,r.support.tail,?_⟩
  exact ((congrArg (fun z=>z++r.support.tail) (supportAppendDropLastPA c l p)).symm.trans (supportAppendPA c (l.append p) r).symm).trans (congrArg Walk.support eq.symm)
theorem dartsInfixOfSubwalkPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d e:V} {p:G.Walk a b} {q:G.Walk d e} (h:p.IsSubwalk q) :
    p.darts <:+: q.darts := by
  obtain ⟨l,r,eq⟩:=h
  refine ⟨l.darts,r.darts,?_⟩
  exact ((congrArg (fun z=>z++r.darts) (dartsAppendPA c l p)).symm.trans (dartsAppendPA c (l.append p) r).symm).trans (congrArg Walk.darts eq.symm)
theorem edgesInfixOfSubwalkPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d e:V} {p:G.Walk a b} {q:G.Walk d e} (h:p.IsSubwalk q) :
    p.edges <:+: q.edges := by
  obtain ⟨l,r,eq⟩:=h
  refine ⟨l.edges,r.edges,?_⟩
  exact ((congrArg (fun z=>z++r.edges) (edgesAppendPA c l p)).symm.trans (edgesAppendPA c (l.append p) r).symm).trans (congrArg Walk.edges eq.symm)
theorem infixSubsetCF {α:Type u} {l r:List α} (h:l<:+:r) (a:α) (ha:a∈l) : a∈r := by
  obtain ⟨p,q,e⟩:=h
  exact e ▸ (memAppendCF a (p++l) q).mpr (Or.inl ((memAppendCF a p l).mpr (Or.inr ha)))
theorem supportSubsetSubwalkPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d e:V} {p:G.Walk a b} {q:G.Walk d e}
    (h:p.IsSubwalk q) (a':V) (ha:a'∈p.support) : a'∈q.support :=
  infixSubsetCF (supportInfixOfSubwalkPA c h) a' ha
theorem edgesSubsetSubwalkPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d e:V} {p:G.Walk a b} {q:G.Walk d e}
    (h:p.IsSubwalk q) (a':Sym2 V) (ha:a'∈p.edges) : a'∈q.edges :=
  infixSubsetCF (edgesInfixOfSubwalkPA c h) a' ha
theorem dartsSubsetSubwalkPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d e:V} {p:G.Walk a b} {q:G.Walk d e}
    (h:p.IsSubwalk q) (a':G.Dart) (ha:a'∈p.darts) : a'∈q.darts :=
  infixSubsetCF (dartsInfixOfSubwalkPA c h) a' ha
end Peanlib.WalkSubwalkBase
