namespace Peanlib.WalkMapFurther
open SimpleGraph SimpleGraph.Walk Peanlib.WalkLength Peanlib.WalkIndex Peanlib.WalkSupport Peanlib.WalkSupportTake Peanlib.WalkDartIndex Peanlib.WalkDartTake Peanlib.WalkDecompose Peanlib.WalkMapFinite Peanlib.WalkNilIndex
universe u v
abbrev Cert := Peanlib.WalkIndex.Cert
theorem mapLeSupportPA (c:Cert) {V:Type u} {G H:SimpleGraph V} (h:G≤H) {a b:V} (p:G.Walk a b) :
    (p.mapLe h).support=p.support :=
  (supportMapPA c (Hom.ofLE h) p).trans (mapIdCF p.support)
theorem mapLeEdgesPA (c:Cert) {V:Type u} {G H:SimpleGraph V} (h:G≤H) {a b:V} (p:G.Walk a b) :
    (p.mapLe h).edges=p.edges := by
  apply listExtGetCF _ _ ((walkEdgesLengthPA (arithC c) _).trans ((walkMapLenPA c (Hom.ofLE h) p).trans (walkEdgesLengthPA (arithC c) p).symm))
  intro i hi hj
  have e1:(p.mapLe h).getVert i=p.getVert i:=mapVertPA c (Hom.ofLE h) p i
  have e2:(p.mapLe h).getVert (i+1)=p.getVert (i+1):=mapVertPA c (Hom.ofLE h) p (i+1)
  exact (edgeGetPA c _ i hi).trans ((congrArg (fun x=>s(x,(p.mapLe h).getVert (i+1))) e1).trans ((congrArg (fun x=>s(p.getVert i,x)) e2).trans (edgeGetPA c p i hj).symm))
theorem mapLeEdgeSetPA (c:Cert) {V:Type u} {G H:SimpleGraph V} (h:G≤H) {a b:V} (p:G.Walk a b) :
    (p.mapLe h).edgeSet=p.edgeSet :=
  congrArg (fun l:List (Sym2 V)=>{e:Sym2 V| e∈l}) (mapLeEdgesPA c h p)
theorem mapCopyPA (c:Cert) {V:Type u} {W:Type v} {G:SimpleGraph V} {H:SimpleGraph W} (f:G→g H) {a b d e:V} (p:G.Walk a b) (ha:a=d) (hb:b=e) :
    (p.copy ha hb).map f=(p.map f).copy (congrArg f ha) (congrArg f hb) := by
  apply walkExtSupportPA c
  calc
    _=(p.copy ha hb).support.map f:=supportMapPA c f _
    _=p.support.map f:=congrArg (List.map f) (supportCopyCF p ha hb)
    _=(p.map f).support:=(supportMapPA c f p).symm
    _=_:=(supportCopyCF _ _ _).symm
theorem mapEqOfEqPA (c:Cert) {V:Type u} {W:Type v} {G:SimpleGraph V} {H:SimpleGraph W} {a b:V} (p:G.Walk a b) {f:G→g H} (g:G→g H) (e:f=g) :
    p.map f=(p.map g).copy (congrArg (fun k=>k a) e.symm) (congrArg (fun k=>k b) e.symm) := by
  apply walkExtSupportPA c
  calc
    _=p.support.map f:=supportMapPA c f p
    _=p.support.map g:=congrArg (fun k:G→g H=>p.support.map k) e
    _=(p.map g).support:=(supportMapPA c g p).symm
    _=_:=(supportCopyCF _ _ _).symm
theorem mapEqNilPA (c:Cert) {V:Type u} {W:Type v} {G:SimpleGraph V} {H:SimpleGraph W} (f:G→g H) {a:V} {p:G.Walk a a} :
    p.map f=Walk.nil↔p=Walk.nil := by
  constructor
  · intro e
    have hn:(p.map f).Nil:=e.symm ▸ Walk.Nil.nil
    have hnp: p.Nil:=(nilMapPA c f p).mp hn
    cases hnp;rfl
  · intro e;cases e;rfl
end Peanlib.WalkMapFurther
