namespace Peanlib.WalkPredicates
open SimpleGraph SimpleGraph.Walk Peanlib.WalkIndex Peanlib.WalkMapFinite Peanlib.WalkMapFurther Peanlib.WalkPathFinite
abbrev Cert := Peanlib.WalkIndex.Cert

theorem trailMapLePA (c:Cert) {V:Type u} {G H:SimpleGraph V} (h:G≤H) {a b:V} {p:G.Walk a b} :
    (p.mapLe h).IsTrail↔p.IsTrail :=
  ⟨fun t=>⟨Eq.mp (congrArg List.Nodup (mapLeEdgesPA c h p)) t.edges_nodup⟩,
    fun t=>⟨Eq.mpr (congrArg List.Nodup (mapLeEdgesPA c h p)) t.edges_nodup⟩⟩

theorem pathMapLePA (c:Cert) {V:Type u} {G H:SimpleGraph V} (h:G≤H) {a b:V} {p:G.Walk a b} :
    (p.mapLe h).IsPath↔p.IsPath :=
  ⟨fun t=>⟨(trailMapLePA c h).mp t.isTrail,Eq.mp (congrArg List.Nodup (mapLeSupportPA c h p)) t.support_nodup⟩,
    fun t=>⟨(trailMapLePA c h).mpr t.isTrail,Eq.mpr (congrArg List.Nodup (mapLeSupportPA c h p)) t.support_nodup⟩⟩

theorem circuitMapLePA (c:Cert) {V:Type u} {G H:SimpleGraph V} (h:G≤H) {a:V} {p:G.Walk a a} :
    (p.mapLe h).IsCircuit↔p.IsCircuit :=
  ⟨fun t=>⟨(trailMapLePA c h).mp t.isTrail,fun e=>t.ne_nil ((mapEqNilPA c (Hom.ofLE h)).mpr e)⟩,
    fun t=>⟨(trailMapLePA c h).mpr t.isTrail,fun e=>t.ne_nil ((mapEqNilPA c (Hom.ofLE h)).mp e)⟩⟩

theorem cycleMapLePA (c:Cert) {V:Type u} {G H:SimpleGraph V} (h:G≤H) {a:V} {p:G.Walk a a} :
    (p.mapLe h).IsCycle↔p.IsCycle :=
  ⟨fun t=>⟨(circuitMapLePA c h).mp t.isCircuit,Eq.mp (congrArg (fun l:List V=>l.tail.Nodup) (mapLeSupportPA c h p)) t.support_nodup⟩,
    fun t=>⟨(circuitMapLePA c h).mpr t.isCircuit,Eq.mpr (congrArg (fun l:List V=>l.tail.Nodup) (mapLeSupportPA c h p)) t.support_nodup⟩⟩

theorem trailConsPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d:V} (h:G.Adj a b) (p:G.Walk b d) :
    (Walk.cons h p).IsTrail↔p.IsTrail∧Sym2.mk a b∉p.edges := by
  have e:=trailAppendPA c h.toWalk p
  constructor
  · intro ht
    obtain ⟨_,hp,hd⟩:=e.mp ht
    exact ⟨hp,fun hm=>hd (List.Mem.head []) hm⟩
  · rintro ⟨hp,hn⟩
    apply e.mpr
    refine ⟨⟨List.Pairwise.cons (fun _ h=>nomatch h) List.Pairwise.nil⟩,hp,?_⟩
    intro x hx he
    cases hx with
    | head=>exact hn he
    | tail _ h=>nomatch h

theorem pathConsTailPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b d:V} {h:G.Adj a b} {p:G.Walk b d}
    (hp:(Walk.cons h p).IsPath) : p.IsPath :=
  pathAppendRightPA c h.toWalk p hp
end Peanlib.WalkPredicates
