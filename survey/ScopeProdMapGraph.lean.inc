
namespace Peanlib.ScopeProdMap
open Peanlib.SumBasicExact Peanlib.ScopeProdPair
universe u v w z
theorem prodMapInjPA (cert:Cert) {α:Type u} {β:Type v} {γ:Type w} {δ:Type z} (f:α→γ) (g:β→δ)
    (hf:Function.Injective f) (hg:Function.Injective g) : Function.Injective (Prod.map f g) := by
  intro p q h
  have he:=(pairEqPA cert (Prod.map f g p) (Prod.map f g q)).mp h
  exact pairFromComponentsPA cert p q (hf he.1) (hg he.2)
theorem prodMapSurjPA (cert:Cert) {α:Type u} {β:Type v} {γ:Type w} {δ:Type z} (f:α→γ) (g:β→δ)
    (hf:Function.Surjective f) (hg:Function.Surjective g) : Function.Surjective (Prod.map f g) := by
  intro q
  obtain ⟨a,ha⟩:=hf q.1
  obtain ⟨b,hb⟩:=hg q.2
  exact ⟨(a,b),pairFromComponentsPA cert _ q ha hb⟩
theorem prodMapBijPA (cert:Cert) {α:Type u} {β:Type v} {γ:Type w} {δ:Type z} (f:α→γ) (g:β→δ)
    (hf:Function.Bijective f) (hg:Function.Bijective g) : Function.Bijective (Prod.map f g) :=
  ⟨prodMapInjPA cert f g hf.1 hg.1,prodMapSurjPA cert f g hf.2 hg.2⟩
theorem prodMapLeftPA (cert:Cert) {α:Type u} {β:Type v} {γ:Type w} {δ:Type z}
    (f₁:α→β) (g₁:γ→δ) (f₂:β→α) (g₂:δ→γ) (hf:Function.LeftInverse f₁ f₂) (hg:Function.LeftInverse g₁ g₂) :
    Function.LeftInverse (Prod.map f₁ g₁) (Prod.map f₂ g₂) :=
  fun p=>pairFromComponentsPA cert _ p (hf p.1) (hg p.2)
theorem prodMapInjIffPA (cert:Cert) {α:Type u} {β:Type v} {γ:Type w} {δ:Type z} [Nonempty α] [Nonempty β] (f:α→γ) (g:β→δ) :
    Function.Injective (Prod.map f g)↔Function.Injective f∧Function.Injective g := by
  constructor
  · intro h
    constructor
    · intro a b e
      obtain ⟨q⟩:=show Nonempty β from inferInstance
      have he:Prod.map f g (a,q)=Prod.map f g (b,q):=pairFromComponentsPA cert _ _ e rfl
      exact (pairEqPA cert (a,q) (b,q)).mp (h he) |>.1
    · intro a b e
      obtain ⟨q⟩:=show Nonempty α from inferInstance
      have he:Prod.map f g (q,a)=Prod.map f g (q,b):=pairFromComponentsPA cert _ _ rfl e
      exact (pairEqPA cert (q,a) (q,b)).mp (h he) |>.2
  · rintro ⟨hf,hg⟩;exact prodMapInjPA cert f g hf hg
theorem prodMapSurjIffPA (cert:Cert) {α:Type u} {β:Type v} {γ:Type w} {δ:Type z} [Nonempty γ] [Nonempty δ] (f:α→γ) (g:β→δ) :
    Function.Surjective (Prod.map f g)↔Function.Surjective f∧Function.Surjective g := by
  constructor
  · intro h
    constructor
    · intro a
      obtain ⟨q⟩:=show Nonempty δ from inferInstance
      obtain ⟨p,he⟩:=h (a,q)
      exact ⟨p.1,(pairEqPA cert (Prod.map f g p) (a,q)).mp he |>.1⟩
    · intro b
      obtain ⟨q⟩:=show Nonempty γ from inferInstance
      obtain ⟨p,he⟩:=h (q,b)
      exact ⟨p.2,(pairEqPA cert (Prod.map f g p) (q,b)).mp he |>.2⟩
  · rintro ⟨hf,hg⟩;exact prodMapSurjPA cert f g hf hg
theorem prodMapBijIffPA (cert:Cert) {α:Type u} {β:Type v} {γ:Type w} {δ:Type z} [Nonempty α] [Nonempty β] (f:α→γ) (g:β→δ) :
    Function.Bijective (Prod.map f g)↔Function.Bijective f∧Function.Bijective g := by
  have nγ:Nonempty γ:=by obtain ⟨a⟩:=show Nonempty α from inferInstance;exact ⟨f a⟩
  have nδ:Nonempty δ:=by obtain ⟨b⟩:=show Nonempty β from inferInstance;exact ⟨g b⟩
  constructor
  · intro h
    have hi:=(prodMapInjIffPA cert f g).mp h.1
    have hs:=(@prodMapSurjIffPA cert _ _ _ _ nγ nδ f g).mp h.2
    exact ⟨⟨hi.1,hs.1⟩,⟨hi.2,hs.2⟩⟩
  · rintro ⟨hf,hg⟩;exact prodMapBijPA cert f g hf hg
theorem prodMapLeftIffPA (cert:Cert) {α:Type u} {β:Type v} {γ:Type w} {δ:Type z}
    [Nonempty β] [Nonempty δ] (f₁:α→β) (g₁:γ→δ) (f₂:β→α) (g₂:δ→γ) :
    Function.LeftInverse (Prod.map f₁ g₁) (Prod.map f₂ g₂)↔Function.LeftInverse f₁ f₂∧Function.LeftInverse g₁ g₂ := by
  constructor
  · intro h
    constructor
    · intro b
      obtain ⟨d⟩:=show Nonempty δ from inferInstance
      have he:=h (b,d)
      exact (pairEqPA cert _ (b,d)).mp he |>.1
    · intro d
      obtain ⟨b⟩:=show Nonempty β from inferInstance
      have he:=h (b,d)
      exact (pairEqPA cert _ (b,d)).mp he |>.2
  · rintro ⟨hf,hg⟩;exact prodMapLeftPA cert f₁ g₁ f₂ g₂ hf hg
end Peanlib.ScopeProdMap
