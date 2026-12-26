namespace Peanlib.WalkPathRotate
open SimpleGraph SimpleGraph.Walk Peanlib.WalkLength Peanlib.WalkIndex Peanlib.WalkSupport Peanlib.WalkAppendLists Peanlib.WalkAppendDarts Peanlib.WalkFind Peanlib.WalkFindConsequences Peanlib.WalkFindLists Peanlib.WalkSupportRelations Peanlib.WalkRotateFinite Peanlib.WalkPathFinite
universe u
abbrev Cert := Peanlib.WalkRotateFinite.Cert
theorem nodupCommCF {α:Type u} (l r:List α) : (l++r).Nodup↔(r++l).Nodup := by
  constructor
  · intro h
    obtain ⟨hl,hr,hd⟩:=(nodupAppendCF l r).mp h
    exact (nodupAppendCF r l).mpr ⟨hr,hl,fun _ h1 h2=>hd h2 h1⟩
  · intro h
    obtain ⟨hr,hl,hd⟩:=(nodupAppendCF r l).mp h
    exact (nodupAppendCF l r).mpr ⟨hl,hr,fun _ h1 h2=>hd h2 h1⟩
theorem nodupRotateEdgePA (c:Cert) {V:Type u} [DecidableEq V] {G:SimpleGraph V} {a:V} (p:G.Walk a a) (x:V) (h:x∈p.support) :
    (rotateCF p x h).edges.Nodup↔p.edges.Nodup := by
  let l:=(dropUntilCF p x h).edges
  let r:=(takeUntilCF p x h).edges
  have e1:(rotateCF p x h).edges=l++r:=edgesAppendPA (walkC (findC c)) _ _
  have e2:r++l=p.edges:=splitEdgesPA (findC c) p x h
  exact ⟨fun hn=>Eq.mp (congrArg List.Nodup e2) ((nodupCommCF l r).mp (Eq.mp (congrArg List.Nodup e1) hn)),
    fun hn=>Eq.mpr (congrArg List.Nodup e1) ((nodupCommCF l r).mpr (Eq.mpr (congrArg List.Nodup e2) hn))⟩
theorem nodupRotateTailPA (c:Cert) {V:Type u} [DecidableEq V] {G:SimpleGraph V} {a:V} (p:G.Walk a a) (x:V) (h:x∈p.support) :
    (rotateCF p x h).support.tail.Nodup↔p.support.tail.Nodup := by
  let l:=(dropUntilCF p x h).support.tail
  let r:=(takeUntilCF p x h).support.tail
  have e1:(rotateCF p x h).support.tail=l++r:=tailSupportAppendPA (walkC (findC c)) _ _
  have e2:r++l=p.support.tail:=(tailSupportAppendPA (walkC (findC c)) _ _).symm.trans (congrArg (fun p=>p.support.tail) (takeUntilSplitPA (findC c) p x h))
  exact ⟨fun hn=>Eq.mp (congrArg List.Nodup e2) ((nodupCommCF l r).mp (Eq.mp (congrArg List.Nodup e1) hn)),
    fun hn=>Eq.mpr (congrArg List.Nodup e1) ((nodupCommCF l r).mpr (Eq.mpr (congrArg List.Nodup e2) hn))⟩
theorem trailRotatePA (c:Cert) {V:Type u} [DecidableEq V] {G:SimpleGraph V} {a:V} (p:G.Walk a a) (x:V) (h:x∈p.support) :
    (rotateCF p x h).IsTrail↔p.IsTrail :=
  ⟨fun ht=>⟨(nodupRotateEdgePA c p x h).mp ht.edges_nodup⟩,fun ht=>⟨(nodupRotateEdgePA c p x h).mpr ht.edges_nodup⟩⟩
theorem neNilRotatePA (c:Cert) {V:Type u} [DecidableEq V] {G:SimpleGraph V} {a:V} (p:G.Walk a a) (x:V) (h:x∈p.support) :
    rotateCF p x h≠Walk.nil↔p≠Walk.nil := by
  constructor
  · intro hn e
    have hp:p.Nil:=e.symm ▸ Walk.Nil.nil
    exact hn (eqNilCF _ ((nilRotatePA c p x h).mpr hp))
  · intro hn e
    have hp:(rotateCF p x h).Nil:=e.symm ▸ Walk.Nil.nil
    exact hn (eqNilCF p ((nilRotatePA c p x h).mp hp))
theorem circuitRotatePA (c:Cert) {V:Type u} [DecidableEq V] {G:SimpleGraph V} {a:V} (p:G.Walk a a) (x:V) (h:x∈p.support) :
    (rotateCF p x h).IsCircuit↔p.IsCircuit :=
  ⟨fun ht=>⟨(trailRotatePA c p x h).mp ht.isTrail,(neNilRotatePA c p x h).mp ht.ne_nil⟩,
    fun ht=>⟨(trailRotatePA c p x h).mpr ht.isTrail,(neNilRotatePA c p x h).mpr ht.ne_nil⟩⟩
theorem cycleRotatePA (c:Cert) {V:Type u} [DecidableEq V] {G:SimpleGraph V} {a:V} (p:G.Walk a a) (x:V) (h:x∈p.support) :
    (rotateCF p x h).IsCycle↔p.IsCycle :=
  ⟨fun ht=>⟨(circuitRotatePA c p x h).mp ht.isCircuit,(nodupRotateTailPA c p x h).mp ht.support_nodup⟩,
    fun ht=>⟨(circuitRotatePA c p x h).mpr ht.isCircuit,(nodupRotateTailPA c p x h).mpr ht.support_nodup⟩⟩
end Peanlib.WalkPathRotate
