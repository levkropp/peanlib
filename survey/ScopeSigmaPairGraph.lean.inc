
namespace Peanlib.ScopeSigmaPair
open Peanlib.SumBasicExact Peanlib.ScopeProdPair
universe u v w z
def sigmaCell {α:Type u} {β:α→Type v} (p q:Sigma β) (i:Nat) : Prop :=
  if i=0 then p.fst=q.fst else HEq p.snd q.snd
theorem sigmaCellPA (cert:Cert) {α:Type u} {β:α→Type v} (p q:Sigma β)
    (h1:p.fst=q.fst) (h2:HEq p.snd q.snd) (i:Nat) (hi:i<2) : sigmaCell p q i := by
  by_cases e:i=0
  · subst i;exact h1
  · have e1:=bitOne cert hi e;subst i;exact h2
theorem sigmaFromGraphPA (cert:Cert) {α:Type u} {β:α→Type v} (p q:Sigma β) (h:∀ i:Nat,i<2→sigmaCell p q i) : p=q := by
  have h1:p.fst=q.fst:=h 0 (Nat.lt_trans (order01 cert) (Nat.lt_succ_self 1))
  have h2:HEq p.snd q.snd:=h 1 (Nat.lt_succ_self 1)
  cases p with
  | mk a x=>
    cases q with
    | mk b y=>
      change a=b at h1
      subst b
      have e:x=y:=eq_of_heq h2
      subst y;rfl
theorem sigmaFromComponentsPA (cert:Cert) {α:Type u} {β:α→Type v} (p q:Sigma β)
    (h1:p.fst=q.fst) (h2:HEq p.snd q.snd) : p=q :=
  sigmaFromGraphPA cert p q (sigmaCellPA cert p q h1 h2)
theorem sigmaEqIffPA (cert:Cert) {α:Type u} {β:α→Type v} (p q:Sigma β) : p=q↔p.fst=q.fst∧HEq p.snd q.snd := by
  constructor
  · intro h;cases h;exact ⟨rfl,HEq.rfl⟩
  · rintro ⟨h1,h2⟩;exact sigmaFromComponentsPA cert p q h1 h2
theorem sigmaEtaPA (cert:Cert) {α:Type u} {β:α→Type v} (p:Sigma β) : Sigma.mk p.fst p.snd=p :=
  sigmaFromComponentsPA cert _ _ rfl HEq.rfl
theorem sigmaTransportPA (cert:Cert) {α:Type u} {β:α→Type v} {p q:Sigma β} (h:p.fst=q.fst)
    (e:(Eq.recOn h p.snd:β q.fst)=q.snd) : p=q := by
  have he:HEq p.snd q.snd:=by
    cases p with
    | mk a x=>
      cases q with
      | mk b y=>
        change a=b at h
        subst b
        exact heq_of_eq e
  exact sigmaFromComponentsPA cert p q h he
theorem sigmaMkInjPA (cert:Cert) {α:Type u} {β:α→Type v} {a:α} {x y:β a}
    (h:Sigma.mk a x=Sigma.mk a y) : x=y := eq_of_heq ((sigmaEqIffPA cert (Sigma.mk a x) (Sigma.mk a y)).mp h).2
theorem sigmaFunctionEqPA (cert:Cert) {α:Type u} {β:α→Type v} {γ:Type w} [Nonempty γ] {a b:α}
    {f:γ→β a} {g:γ→β b} (h:Sigma.mk a∘f=Sigma.mk b∘g) : a=b∧HEq f g := by
  obtain ⟨i⟩:=show Nonempty γ from inferInstance
  have e:a=b:=(sigmaEqIffPA cert (Sigma.mk a (f i)) (Sigma.mk b (g i))).mp (congrFun h i) |>.1
  subst b
  refine ⟨rfl,?_⟩
  let r:{k:γ→Sigma β // ∀ j,(k j).fst=a}:=⟨Sigma.mk a∘f,fun _=>rfl⟩
  let s:{k:γ→Sigma β // ∀ j,(k j).fst=a}:=⟨Sigma.mk a∘g,fun _=>rfl⟩
  have eq:r=s:=Subtype.ext h
  have ef:=congrArg (fun (t:{k:γ→Sigma β // ∀ j,(k j).fst=a}) (j:γ)=>
    cast (congrArg β (t.property j)) (t.val j).snd) eq
  exact heq_of_eq ef
theorem sigmaSubtypePA (cert:Cert) {α:Type u} {β:Type v} {p:α→β→Prop}
    {x y:Sigma fun a=>Subtype (p a)} (h1:x.fst=y.fst) (h2:(x.snd:β)=(y.snd:β)) : x=y := by
  cases x with
  | mk a x=>
    cases y with
    | mk b y=>
      change a=b at h1
      subst b
      have e:x=y:=Subtype.ext h2
      exact sigmaFromComponentsPA cert _ _ rfl (heq_of_eq e)
theorem sigmaForallPA (cert:Cert) {α:Type u} {β:α→Type v} (p:∀ a,β a→Prop) :
    (∀ a b,p a b)↔∀ x:Sigma β,p x.fst x.snd := by
  constructor
  · intro h x
    exact Eq.mp (congrArg (fun t:Sigma β=>p t.fst t.snd) (sigmaEtaPA cert x)) (h x.fst x.snd)
  · intro h a b;exact h (Sigma.mk a b)
theorem sigmaExistsPA (cert:Cert) {α:Type u} {β:α→Type v} (p:∀ a,β a→Prop) :
    (∃ a b,p a b)↔∃ x:Sigma β,p x.fst x.snd := by
  constructor
  · rintro ⟨a,b,h⟩
    exact ⟨Sigma.mk a b,Eq.mp (congrArg (fun t:Sigma β=>p t.fst t.snd) (sigmaEtaPA cert (Sigma.mk a b))) h⟩
  · rintro ⟨x,h⟩;exact ⟨x.fst,x.snd,h⟩
theorem sigmaFstSurjPA (cert:Cert) {α:Type u} {β:α→Type v} (h:∀ a,Nonempty (β a)) :
    Function.Surjective (@Sigma.fst α β) := by
  intro a
  obtain ⟨b⟩:=h a
  exact ⟨Sigma.mk a b,congrArg Sigma.fst (sigmaEtaPA cert (Sigma.mk a b))⟩
theorem sigmaFstSurjIffPA (cert:Cert) {α:Type u} {β:α→Type v} :
    Function.Surjective (@Sigma.fst α β)↔∀ a,Nonempty (β a) := by
  constructor
  · intro h a
    obtain ⟨x,e⟩:=h a
    exact e ▸ Nonempty.intro x.snd
  · exact sigmaFstSurjPA cert
theorem sigmaFstInjPA (cert:Cert) {α:Type u} {β:α→Type v} (h:∀ a,Subsingleton (β a)) :
    Function.Injective (@Sigma.fst α β) := by
  intro p q e
  cases p with
  | mk a x=>
    cases q with
    | mk b y=>
      change a=b at e
      subst b
      exact sigmaFromComponentsPA cert _ _ rfl (heq_of_eq (@Subsingleton.elim _ (h a) x y))
theorem sigmaFstInjIffPA (cert:Cert) {α:Type u} {β:α→Type v} :
    Function.Injective (@Sigma.fst α β)↔∀ a,Subsingleton (β a) := by
  constructor
  · intro h a
    exact ⟨fun x y=>sigmaMkInjPA cert (h (show Sigma.fst (Sigma.mk a x)=Sigma.fst (Sigma.mk a y) from rfl))⟩
  · exact sigmaFstInjPA cert
theorem sigmaMapMkPA (cert:Cert) {α:Type u} {β:α→Type v} {γ:Type w} {δ:γ→Type z} (f:α→γ) (g:∀ a,β a→δ (f a)) (a:α) (b:β a) :
    Sigma.map f g (Sigma.mk a b)=Sigma.mk (f a) (g a b) := sigmaFromComponentsPA cert _ _ rfl HEq.rfl
theorem sigmaMapInjPA (cert:Cert) {α:Type u} {β:α→Type v} {γ:Type w} {δ:γ→Type z}
    (f:α→γ) (g:∀ a,β a→δ (f a)) (hf:Function.Injective f) (hg:∀ a,Function.Injective (g a)) :
    Function.Injective (Sigma.map f g) := by
  intro p q h
  cases p with
  | mk a x=>
    cases q with
    | mk b y=>
      have e:a=b:=hf ((sigmaEqIffPA cert (Sigma.map f g (Sigma.mk a x)) (Sigma.map f g (Sigma.mk b y))).mp h).1
      subst b
      have ex: x=y:=hg a (sigmaMkInjPA cert h)
      exact sigmaFromComponentsPA cert _ _ rfl (heq_of_eq ex)
theorem sigmaMapFiberInjPA (cert:Cert) {α:Type u} {β:α→Type v} {γ:Type w} {δ:γ→Type z}
    (f:α→γ) (g:∀ a,β a→δ (f a)) (h:Function.Injective (Sigma.map f g)) (a:α) : Function.Injective (g a) := by
  intro x y e
  have he:Sigma.map f g (Sigma.mk a x)=Sigma.map f g (Sigma.mk a y):=
    sigmaFromComponentsPA cert _ _ rfl (heq_of_eq e)
  exact sigmaMkInjPA cert (h he)
theorem sigmaMapInjIffPA (cert:Cert) {α:Type u} {β:α→Type v} {γ:Type w} {δ:γ→Type z}
    (f:α→γ) (g:∀ a,β a→δ (f a)) (hf:Function.Injective f) :
    Function.Injective (Sigma.map f g)↔∀ a,Function.Injective (g a) :=
  ⟨fun h=>sigmaMapFiberInjPA cert f g h,sigmaMapInjPA cert f g hf⟩
theorem sigmaMapSurjPA (cert:Cert) {α:Type u} {β:α→Type v} {γ:Type w} {δ:γ→Type z}
    (f:α→γ) (g:∀ a,β a→δ (f a)) (hf:Function.Surjective f) (hg:∀ a,Function.Surjective (g a)) :
    Function.Surjective (Sigma.map f g) := by
  intro q
  cases q with
  | mk a b=>
    obtain ⟨x,e⟩:=hf a
    subst a
    obtain ⟨y,ey⟩:=hg x b
    exact ⟨Sigma.mk x y,sigmaFromComponentsPA cert _ _ rfl (heq_of_eq ey)⟩
theorem prodToSigmaInjPA (cert:Cert) {α:Type u} {β:Type v} :
    Function.Injective (@Prod.toSigma α β) := by
  intro p q e
  have he:=(sigmaEqIffPA cert p.toSigma q.toSigma).mp e
  exact pairFromComponentsPA cert p q he.1 (eq_of_heq he.2)
theorem prodToSigmaFstPA (cert:Cert) {α:Type u} {β:Type v} (p:α×β) : p.toSigma.fst=p.fst :=
  congrArg Prod.fst (pairEtaPA cert p)
theorem prodToSigmaSndPA (cert:Cert) {α:Type u} {β:Type v} (p:α×β) : p.toSigma.snd=p.snd :=
  congrArg Prod.snd (pairEtaPA cert p)
theorem prodToSigmaMkPA (cert:Cert) {α:Type u} {β:Type v} (a:α) (b:β) :
    (a,b).toSigma=Sigma.mk (β:=fun _=>β) a b := sigmaFromComponentsPA cert _ _ rfl HEq.rfl
def psigmaCell {α:Sort u} {β:α→Sort v} (p q:PSigma β) (i:Nat) : Prop :=
  if i=0 then p.fst=q.fst else HEq p.snd q.snd
theorem psigmaCellPA (cert:Cert) {α:Sort u} {β:α→Sort v} (p q:PSigma β)
    (h1:p.fst=q.fst) (h2:HEq p.snd q.snd) (i:Nat) (hi:i<2) : psigmaCell p q i := by
  by_cases e:i=0
  · subst i;exact h1
  · have e1:=bitOne cert hi e;subst i;exact h2
theorem psigmaFromGraphPA (cert:Cert) {α:Sort u} {β:α→Sort v} (p q:PSigma β) (h:∀ i:Nat,i<2→psigmaCell p q i) : p=q := by
  have h1:p.fst=q.fst:=h 0 (Nat.lt_trans (order01 cert) (Nat.lt_succ_self 1))
  have h2:HEq p.snd q.snd:=h 1 (Nat.lt_succ_self 1)
  cases p with
  | mk a x=>
    cases q with
    | mk b y=>
      change a=b at h1
      subst b
      have e:x=y:=eq_of_heq h2
      subst y;rfl
theorem psigmaFromComponentsPA (cert:Cert) {α:Sort u} {β:α→Sort v} (p q:PSigma β)
    (h1:p.fst=q.fst) (h2:HEq p.snd q.snd) : p=q :=
  psigmaFromGraphPA cert p q (psigmaCellPA cert p q h1 h2)
theorem psigmaEqIffPA (cert:Cert) {α:Sort u} {β:α→Sort v} (p q:PSigma β) : p=q↔p.fst=q.fst∧HEq p.snd q.snd := by
  constructor
  · intro h;cases h;exact ⟨rfl,HEq.rfl⟩
  · rintro ⟨h1,h2⟩;exact psigmaFromComponentsPA cert p q h1 h2
theorem psigmaEtaPA (cert:Cert) {α:Sort u} {β:α→Sort v} (p:PSigma β) : PSigma.mk p.fst p.snd=p :=
  psigmaFromComponentsPA cert _ _ rfl HEq.rfl
theorem psigmaElimPA (cert:Cert) {α:Sort u} {β:α→Sort v} {γ:Sort w} (f:∀ a,β a→γ) (a:α) (b:β a) :
    PSigma.elim f (PSigma.mk a b)=f a b :=
  congrArg (PSigma.elim f) (psigmaEtaPA cert (PSigma.mk a b))
theorem psigmaSubtypePA (cert:Cert) {α:Sort u} {β:Sort v} {p:α→β→Prop}
    {x y:PSigma fun a=>Subtype (p a)} (h1:x.fst=y.fst) (h2:(x.snd:β)=(y.snd:β)) : x=y := by
  cases x with
  | mk a x=>
    cases y with
    | mk b y=>
      change a=b at h1
      subst b
      have e:x=y:=Subtype.ext h2
      exact psigmaFromComponentsPA cert _ _ rfl (heq_of_eq e)
end Peanlib.ScopeSigmaPair
