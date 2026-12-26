namespace Peanlib.ComputationMapFinite
open Computation Peanlib.ComputationLength Peanlib.FinPredicate
universe u v w x
theorem mapReadCF {α:Type u} {β:Type v} (f:α→β) (s:Computation α) (n:Nat) : (map f s).val n=Option.map f (s.val n) := by
  obtain ⟨g,hg⟩:=s
  change Option.casesOn (g n) none (some ∘ f)=Option.map f (g n)
  cases g n <;> rfl
theorem memMapPA (c:Cert) {α:Type u} {β:Type v} (f:α→β) {s:Computation α} {a:α} (h:a∈s) : f a∈map f s := by
  let ht:Terminates s:=⟨⟨a,h⟩⟩
  have e:=getEqPA c s ht h
  have r:=getAtPA c s ht
  rw [e] at r
  exact ⟨lengthCF s ht,(congrArg (Option.map f) r).trans (mapReadCF f s _).symm⟩
theorem memOfMapPA (c:Cert) {α:Type u} {β:Type v} {f:α→β} {s:Computation α} {b:β} (h:b∈map f s) : ∃ a,a∈s∧f a=b := by
  let ht:Terminates (map f s):=⟨⟨b,h⟩⟩
  have e:=getEqPA c (map f s) ht h
  have r:=getAtPA c (map f s) ht
  rw [e,mapReadCF] at r
  cases er:s.val (lengthCF (map f s) ht) with
  | none=>rw [er] at r;nomatch r
  | some a=>rw [er] at r;exact ⟨a,⟨lengthCF (map f s) ht,er.symm⟩,(Option.some.inj r).symm⟩
theorem mapTermIffPA (c:Cert) {α:Type u} {β:Type v} (f:α→β) (s:Computation α) : Terminates (map f s)↔Terminates s :=
  ⟨fun ⟨⟨_,h⟩⟩=>let ⟨a,ha,_⟩:=memOfMapPA c h;⟨⟨a,ha⟩⟩,fun ⟨⟨a,h⟩⟩=>⟨⟨f a,memMapPA c f h⟩⟩⟩
theorem mapCongrPA (c:Cert) {α:Type u} {β:Type v} {s t:Computation α} {f:α→β} (h:Computation.Equiv s t) : Computation.Equiv (map f s) (map f t) := by
  intro b
  refine ⟨?_,?_⟩
  · intro hb
    obtain ⟨a,ha,e⟩:=memOfMapPA c hb
    exact e ▸ memMapPA c f ((h a).mp ha)
  · intro hb
    obtain ⟨a,ha,e⟩:=memOfMapPA c hb
    exact e ▸ memMapPA c f ((h a).mpr ha)
theorem liftMapPA (c:Cert) {α:Type u} {β:Type v} {γ:Type w} {δ:Type x} (R:α→β→Prop) (S:γ→δ→Prop)
    {s:Computation α} {t:Computation β} {f:α→γ} {g:β→δ}
    (h:LiftRel R s t) (r:∀ {a b},R a b→S (f a) (g b)) : LiftRel S (map f s) (map g t) := by
  constructor
  · intro y hy
    obtain ⟨a,ha,e⟩:=memOfMapPA c hy
    obtain ⟨b,hb,rel⟩:=h.1 ha
    exact ⟨g b,memMapPA c g hb,e ▸ r rel⟩
  · intro z hz
    obtain ⟨b,hb,e⟩:=memOfMapPA c hz
    obtain ⟨a,ha,rel⟩:=h.2 hb
    exact ⟨f a,memMapPA c f ha,e ▸ r rel⟩
end Peanlib.ComputationMapFinite
