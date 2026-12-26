namespace Peanlib.ComputationRelation
open Computation Peanlib.ComputationLength Peanlib.ComputationResults Peanlib.ComputationBindCore Peanlib.ComputationBindResults Peanlib.FinPredicate
universe u v w x
theorem promisesPA (c:Cert) {α:Type u} {s:Computation α} {a:α} (h:a∈s) : Promises s a := fun _ hb=>memUniquePA c s h hb
theorem getPromisesPA (c:Cert) {α:Type u} (s:Computation α) (h:Terminates s) : Promises s (getCF c s h) := fun _ hb=>getEqPA c s h hb
theorem getEqPromisesPA (c:Cert) {α:Type u} (s:Computation α) (h:Terminates s) {a:α} (hp:Promises s a) : getCF c s h=a :=
  (hp (getMemPA c s h)).symm
theorem memOfGetEqPA (c:Cert) {α:Type u} (s:Computation α) (h:Terminates s) {a:α} (e:getCF c s h=a) : a∈s :=
  e ▸ getMemPA c s h
theorem eqPureMemPA (c:Cert) {α:Type u} {a b:α} (h:b∈Computation.pure a) : b=a :=
  memUniquePA c _ h (show a∈Computation.pure a from ⟨0,rfl⟩)
theorem memPureIffPA (c:Cert) {α:Type u} (a b:α) : a∈Computation.pure b↔a=b :=
  ⟨eqPureMemPA c,fun e=>e.symm ▸ (show b∈Computation.pure b from ⟨0,rfl⟩)⟩
theorem equivOfMemPA (c:Cert) {α:Type u} {s t:Computation α} {a:α} (hs:a∈s) (ht:a∈t) : Computation.Equiv s t := by
  intro b
  exact ⟨fun h=>(memUniquePA c s h hs).symm ▸ ht,fun h=>(memUniquePA c t h ht).symm ▸ hs⟩
theorem equivPurePA (c:Cert) {α:Type u} {s:Computation α} {a:α} (h:a∈s) : Computation.Equiv s (Computation.pure a) :=
  equivOfMemPA c h (show a∈Computation.pure a from ⟨0,rfl⟩)
theorem getEquivPA (c:Cert) {α:Type u} {s t:Computation α} (e:Computation.Equiv s t) (hs:Terminates s) (ht:Terminates t) : getCF c s hs=getCF c t ht :=
  getEqPA c s hs ((e _).mpr (getMemPA c t ht))
theorem relOfLiftPA (c:Cert) {α:Type u} {β:Type v} {R:α→β→Prop} {s:Computation α} {t:Computation β} (e:LiftRel R s t) {a:α} {b:β} (ha:a∈s) (hb:b∈t) : R a b := by
  obtain ⟨b',hb',r⟩:=e.1 ha
  exact memUniquePA c t hb' hb ▸ r
theorem liftOfMemPA (c:Cert) {α:Type u} {β:Type v} {R:α→β→Prop} {s:Computation α} {t:Computation β} {a:α} {b:β} (ha:a∈s) (hb:b∈t) (h:R a b) : LiftRel R s t :=
  ⟨fun ha'=>⟨b,hb,memUniquePA c s ha ha' ▸ h⟩,fun hb'=>⟨a,ha,memUniquePA c t hb hb' ▸ h⟩⟩
theorem liftPureLeftPA (c:Cert) {α:Type u} {β:Type v} (R:α→β→Prop) (a:α) (t:Computation β) :
    LiftRel R (Computation.pure a) t↔∃ b,b∈t∧R a b :=
  ⟨fun h=>h.1 (show a∈Computation.pure a from ⟨0,rfl⟩),fun ⟨b,hb,r⟩=>liftOfMemPA c (show a∈Computation.pure a from ⟨0,rfl⟩) hb r⟩
theorem liftPureRightPA (c:Cert) {α:Type u} {β:Type v} (R:α→β→Prop) (s:Computation α) (b:β) :
    LiftRel R s (Computation.pure b)↔∃ a,a∈s∧R a b :=
  ⟨fun h=>h.2 (show b∈Computation.pure b from ⟨0,rfl⟩),fun ⟨a,ha,r⟩=>liftOfMemPA c ha (show b∈Computation.pure b from ⟨0,rfl⟩) r⟩
theorem liftPurePA (c:Cert) {α:Type u} {β:Type v} (R:α→β→Prop) (a:α) (b:β) :
    LiftRel R (Computation.pure a) (Computation.pure b)↔R a b :=
  ⟨fun h=>relOfLiftPA c h (show a∈Computation.pure a from ⟨0,rfl⟩) (show b∈Computation.pure b from ⟨0,rfl⟩),
    fun h=>liftOfMemPA c (show a∈Computation.pure a from ⟨0,rfl⟩) (show b∈Computation.pure b from ⟨0,rfl⟩) h⟩
theorem liftBindPA (c:Cert) {α:Type u} {β:Type v} {γ:Type w} {δ:Type x}
    (R:α→β→Prop) (S:γ→δ→Prop) {s:Computation α} {t:Computation β}
    {f:α→Computation γ} {g:β→Computation δ} (h:LiftRel R s t)
    (hfg:∀ {a b},R a b→LiftRel S (f a) (g b)) : LiftRel S (bindCF s f) (bindCF t g) := by
  constructor
  · intro y hy
    obtain ⟨a,ha,hya⟩:=memOfBindPA c hy
    obtain ⟨b,hb,r⟩:=h.1 ha
    obtain ⟨z,hz,sr⟩:=(hfg r).1 hya
    exact ⟨z,memBindPA c hb hz,sr⟩
  · intro z hz
    obtain ⟨b,hb,hzb⟩:=memOfBindPA c hz
    obtain ⟨a,ha,r⟩:=h.2 hb
    obtain ⟨y,hy,sr⟩:=(hfg r).2 hzb
    exact ⟨y,memBindPA c ha hy,sr⟩
theorem bindCongrPA (c:Cert) {α:Type u} {β:Type v} {s t:Computation α} {f g:α→Computation β}
    (h:Computation.Equiv s t) (hf:∀ a,Computation.Equiv (f a) (g a)) : Computation.Equiv (bindCF s f) (bindCF t g) := by
  intro b
  constructor
  · intro hb
    obtain ⟨a,ha,hab⟩:=memOfBindPA c hb
    exact memBindPA c ((h a).mp ha) ((hf a b).mp hab)
  · intro hb
    obtain ⟨a,ha,hab⟩:=memOfBindPA c hb
    exact memBindPA c ((h a).mpr ha) ((hf a b).mpr hab)
theorem bindPromisesPA (c:Cert) {α:Type u} {β:Type v} {s:Computation α} {f:α→Computation β} {a:α} {b:β}
    (ha:Promises s a) (hb:Promises (f a) b) : Promises (bindCF s f) b := by
  intro b' h
  obtain ⟨a',ha',hb'⟩:=memOfBindPA c h
  exact hb ((ha ha').symm ▸ hb')
end Peanlib.ComputationRelation
