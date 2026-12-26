import ClosureMachine
open Lean4Lean CompactDependent OpenSlots ClosureTrim RawEnv EnvProjection ClosureMachine
namespace ClosureLink

theorem kept_semantic (o:Obs) (c:Checked o) :
    erase c.view=((erase c.term).instL c.levels).subst (total (project (o.values c.key.ctx) c.kept)) := by
  rw [c.semantic]
  exact (trim_universe_semantic _ _ _ _
    (project_agree _ _ _ _ c.exactTrim c.requiredView)).symm

/-- Independent body readback of the actual closure value, under its binder,
agrees with source original body lifted simultaneous substitution and kept
environment. The stored native Pi domain is separately shape checked. -/
theorem body_semantic (o:Obs) (c:Checked o) (b:RExpr)
    (hb:bodyOf c.node c.view=some b) :
    ∃ src,bodyOf c.node c.term=some src ∧
      erase b=((erase src).instL c.levels).subst (total (project (o.values c.key.ctx) c.kept)).lift := by
  have hs:=kept_semantic o c
  have hshape:=c.shape
  cases hv:c.view with
  | bvar i=>simp [hv,bodyOf] at hb
  | sort l=>simp [hv,bodyOf] at hb
  | const n ls=>simp [hv,bodyOf] at hb
  | app f a=>simp [hv,bodyOf] at hb
  | nat n=>simp [hv,bodyOf] at hb
  | lam a body=>
    simp only [hv,bodyOf] at hb
    split at hb
    next hk =>
      simp at hb; subst b
      cases ht:c.term with
      | lam A B=>
        refine ⟨B,by simp [ht,bodyOf,hk],?_⟩
        simp [hv,ht,erase,VExpr.instL,VExpr.subst] at hs
        exact hs.2
      | bvar i=>simp [shapeOK,hv,ht,hk] at hshape
      | sort l=>simp [shapeOK,hv,ht,hk] at hshape
      | const n ls=>simp [shapeOK,hv,ht,hk] at hshape
      | app f a=>simp [shapeOK,hv,ht,hk] at hshape
      | pi A B=>simp [shapeOK,hv,ht,hk] at hshape
      | nat n=>simp [shapeOK,hv,ht,hk] at hshape
    next hk=>simp at hb
  | pi a body=>
    simp only [hv,bodyOf] at hb
    split at hb
    next hk =>
      simp at hb; subst b
      cases ht:c.term with
      | pi A B=>
        refine ⟨B,by simp [ht,bodyOf,hk],?_⟩
        simp [hv,ht,erase,VExpr.instL,VExpr.subst] at hs
        exact hs.2
      | bvar i=>simp [shapeOK,hv,ht,hk] at hshape
      | sort l=>simp [shapeOK,hv,ht,hk] at hshape
      | const n ls=>simp [shapeOK,hv,ht,hk] at hshape
      | app f a=>simp [shapeOK,hv,ht,hk] at hshape
      | lam A B=>simp [shapeOK,hv,ht,hk] at hshape
      | nat n=>simp [shapeOK,hv,ht,hk] at hshape
    next hk=>simp at hb

/-- Source-linked ordinary inst_miss of an already checked closure from
the very same native value ID and contextual scope. Actual node/source/sub/
kept-env observations determine the same body and substitution exactly. -/
theorem instantiated_checked_closure (o:Obs) (c:Checked o) (i:CheckedInst o)
    (rawId:i.key.clo=c.out) (scope:i.key.ctx=c.key.ctx)
    (b:RExpr) (hb:bodyOf c.node c.view=some b) :
    erase i.view=(erase b).inst (erase i.arg) := by
  have hn:i.node=c.node := by
    have h:=i.nodeRead
    rw [rawId,c.nodeRead] at h
    exact (Option.some.inj h).symm
  obtain ⟨src,hs,hsem⟩:=body_semantic o c b hb
  have ht:i.term=c.term := by
    have h:=i.termRead
    rw [hn,c.payload.1,c.termRead] at h
    exact (Option.some.inj h).symm
  have hls:i.ls=c.levels := by
    have h:=i.subRead
    rw [hn,c.payload.2,c.subRead] at h
    exact (Option.some.inj h).symm
  have hraw:i.raw=c.kept := by
    have h:=i.envRead
    rw [hn,c.keptRead] at h
    exact (Option.some.inj h).symm
  have hbody:i.body=src := by
    have h:=i.bodyRead
    rw [hn,ht,hs] at h
    exact (Option.some.inj h).symm
  rw [i.semantic,hbody,hls,hraw,scope,←hsem]

#print axioms kept_semantic
#print axioms body_semantic
#print axioms instantiated_checked_closure
end ClosureLink