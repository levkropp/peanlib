namespace Peanlib.WalkBypass
open SimpleGraph SimpleGraph.Walk Peanlib.WalkFind Peanlib.WalkFindLists Peanlib.WalkFindConsequences Peanlib.ScopeListSum List

theorem boolOrCommCF (a b:Bool) : (a||b)=(b||a) := by cases a <;> cases b <;> rfl

def symMark {V:Type u} [DecidableEq V] (x:V) : Sym2 V→Bool :=
  Quot.lift (fun p:V×V=>decide (x=p.1)||decide (x=p.2))
    (fun p q h=>by cases h with | refl a b=>rfl | swap a b=>exact boolOrCommCF _ _)

theorem symMarkSelf {V:Type u} [DecidableEq V] (x y:V) : symMark x (Sym2.mk x y)=true := by
  change (decide (x=x)||decide (x=y))=true
  rw [decide_eq_true rfl]
  rfl

theorem symMarkRead {V:Type u} [DecidableEq V] (x a b:V) (h:symMark x (Sym2.mk a b)=true) : x=a∨x=b := by
  change (decide (x=a)||decide (x=b))=true at h
  by_cases ha:x=a
  · exact Or.inl ha
  · by_cases hb:x=b
    · exact Or.inr hb
    · rw [decide_eq_false ha,decide_eq_false hb] at h
      cases h

theorem symPairEndpoint {V:Type u} [DecidableEq V] {x y a b:V}
    (h:Sym2.mk x y=Sym2.mk a b) : x=a∨x=b :=
  symMarkRead _ _ _ ((congrArg (symMark x) h).symm.trans (symMarkSelf x y))

theorem memConsCF {α:Type u} {x a:α} {l:List α} (h:x∈a::l) : x=a∨x∈l := by
  cases h with | head=>exact Or.inl rfl | tail _ h=>exact Or.inr h

theorem edgeEndpointMemPA (c:Cert) {V:Type u} [DecidableEq V] {G:SimpleGraph V} {a b x y:V}
    (p:G.Walk a b) (h:Sym2.mk x y∈p.edges) : x∈p.support := by
  induction p with
  | nil=>nomatch h
  | @cons a d b e p ih=>
    change Sym2.mk x y∈Sym2.mk a d::p.edges at h
    cases memConsCF h with
    | inl he=>
      cases symPairEndpoint he with
      | inl eq=>subst x;exact List.Mem.head _
      | inr eq=>subst x;exact List.Mem.tail _ (startMemPA c p)
    | inr ht=>exact List.Mem.tail _ (ih ht)

theorem nodupConsParts {α:Type u} {a:α} {l:List α} (h:(a::l).Nodup) :
    a∉l∧l.Nodup := by
  cases h with | cons hd ht=>exact ⟨fun hm=>hd _ hm rfl,ht⟩

theorem nodupConsCF {α:Type u} {a:α} {l:List α} (ha:a∉l) (hl:l.Nodup) : (a::l).Nodup :=
  List.Pairwise.cons (fun x hx eq=>ha (eq.symm ▸ hx)) hl

theorem supportToEdgesND (c:Cert) {V:Type u} [DecidableEq V] {G:SimpleGraph V} {a b:V}
    (p:G.Walk a b) (h:p.support.Nodup) : p.edges.Nodup := by
  induction p with
  | nil=>exact List.Pairwise.nil
  | @cons a d b e p ih=>
    change (Sym2.mk a d::p.edges).Nodup
    have h':a∉p.support∧p.support.Nodup:=nodupConsParts h
    apply nodupConsCF
    · intro hm
      exact h'.1 (edgeEndpointMemPA c p hm)
    · exact ih h'.2

theorem sublistNodupCF {α:Type u} {l r:List α} (h:l<+r) (hr:r.Nodup) : l.Nodup := by
  induction h with
  | slnil=>exact List.Pairwise.nil
  | cons a h ih=>exact ih (nodupConsParts hr).2
  | cons_cons a h ih=>
    have parts:=nodupConsParts hr
    exact nodupConsCF (fun hh=>parts.1 (h.subset hh)) (ih parts.2)

theorem bypassSupportND (c:Cert) {V:Type u} [DecidableEq V] {G:SimpleGraph V} {a b:V}
    (p:G.Walk a b) : (bypassCF p).support.Nodup := by
  induction p with
  | nil=>exact nodupConsCF (fun h=>nomatch h) List.Pairwise.nil
  | @cons a d b e p ih=>
    rw [bypassCF]
    letI : Decidable (a∈(bypassCF p).support):=decMemCF a (bypassCF p).support
    by_cases h:a∈(bypassCF p).support
    · rw [dif_pos h]
      exact sublistNodupCF (suffixSublistCF (supportDropSuffixPA c (bypassCF p) a h)) ih
    · rw [dif_neg h]
      exact nodupConsCF h ih

theorem bypassPathPA (c:Cert) {V:Type u} [DecidableEq V] {G:SimpleGraph V} {a b:V}
    (p:G.Walk a b) : (bypassCF p).IsPath :=
  ⟨⟨supportToEdgesND c _ (bypassSupportND c p)⟩,bypassSupportND c p⟩

theorem cycleOfCircuitPA (c:Cert) {V:Type u} [DecidableEq V] {G:SimpleGraph V} {a:V}
    {p:G.Walk a a} (h:p.IsCircuit) : (cycleBypassCF p).IsCycle := by
  cases p with
  | nil=>exact False.elim (h.ne_nil rfl)
  | @cons a d _ e p=>
    have hp:(Sym2.mk a d::p.edges).Nodup:=h.isTrail.edges_nodup
    have nn:Sym2.mk a d∉(bypassCF p).edges:=fun hm=>(nodupConsParts hp).1 ((bypassEdgesPA c p).subset hm)
    have nd:(Sym2.mk a d::(bypassCF p).edges).Nodup:=nodupConsCF nn (bypassPathPA c p).isTrail.edges_nodup
    have hn:Walk.cons e (bypassCF p)≠Walk.nil:=fun eq=>Nat.noConfusion (congrArg Walk.length eq)
    exact ⟨⟨⟨nd⟩,hn⟩,bypassSupportND c p⟩

theorem cycleOfTrailPA (c:Cert) {V:Type u} [DecidableEq V] {G:SimpleGraph V} {a:V}
    {p:G.Walk a a} (hn:p≠Walk.nil) (h:p.IsTrail) : (cycleBypassCF p).IsCycle :=
  cycleOfCircuitPA c (⟨h,hn⟩ : p.IsCircuit)

end Peanlib.WalkBypass
