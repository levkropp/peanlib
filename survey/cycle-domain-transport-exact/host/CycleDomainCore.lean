-- Source-only draft. Full native arbitrary carrier, predicates and supplied
-- decidability; finite signed orbit witness arithmetic via actual SameCycle PA.
import SameCycleTransport
open Peanlib.SameCycleCore Peanlib.SameCycleTransport
namespace Peanlib.CycleDomainCore
universe u v w
set_option maxHeartbeats 0
set_option maxRecDepth 100000
variable {A:Type u}{B:Type v}{D:Type w}

def equivSymmCF (e:A≃B):B≃A:=⟨e.invFun,e.toFun,e.right_inv,e.left_inv⟩
def equivTransCF (e:A≃B)(f:B≃D):A≃D:=
  ⟨fun x=>f.toFun (e.toFun x),fun z=>e.invFun (f.invFun z),
   fun x=>(congrArg e.invFun (f.left_inv (e.toFun x))).trans (e.left_inv x),
   fun z=>(congrArg f.toFun (e.right_inv (f.invFun z))).trans (f.right_inv z)⟩
def equivConjCF (e:A≃B)(p:Equiv.Perm A):Equiv.Perm B:=
  equivTransCF (equivTransCF (equivSymmCF e) p) e

theorem equivInjCF (e:A≃B){x y:A}(h:e.toFun x=e.toFun y):x=y :=
  (e.left_inv x).symm.trans ((congrArg e.invFun h).trans (e.left_inv y))

def subtypeCF (f:Equiv.Perm A){p:A→Prop}(h:∀ x,p (f.toFun x)↔p x):Equiv.Perm (Subtype p) :=
  ⟨fun x=>⟨f.toFun x.val,(h _).mpr x.property⟩,
   fun x=>⟨f.invFun x.val,(h _).mp (Eq.mp (congrArg p (f.right_inv x.val).symm) x.property)⟩,
   fun x=>Subtype.eq (f.left_inv x.val),
   fun x=>Subtype.eq (f.right_inv x.val)⟩

def sumCongrCF {A₁ A₂ B₁ B₂:Type*}(e:A₁≃B₁)(f:A₂≃B₂):A₁⊕A₂≃B₁⊕B₂ :=
  ⟨Sum.map e.toFun f.toFun,Sum.map e.invFun f.invFun,
   fun x=>by cases x with
     | inl x=>exact congrArg Sum.inl (e.left_inv x)
     | inr x=>exact congrArg Sum.inr (f.left_inv x),
   fun x=>by cases x with
     | inl x=>exact congrArg Sum.inl (e.right_inv x)
     | inr x=>exact congrArg Sum.inr (f.right_inv x)⟩

def sumComplCF (p:A→Prop)[DecidablePred p] : Subtype p ⊕ Subtype (fun a=>¬p a) ≃ A :=
  ⟨Sum.elim Subtype.val Subtype.val,
   fun a=>if h:p a then Sum.inl ⟨a,h⟩ else Sum.inr ⟨a,h⟩,
   fun x=>by cases x with
     | inl x=>change (if h:p x.val then (Sum.inl ⟨x.val,h⟩ : Subtype p ⊕ Subtype (fun a=>¬p a)) else Sum.inr ⟨x.val,h⟩)=Sum.inl x; rw [dif_pos x.property]
     | inr x=>change (if h:p x.val then (Sum.inl ⟨x.val,h⟩ : Subtype p ⊕ Subtype (fun a=>¬p a)) else Sum.inr ⟨x.val,h⟩)=Sum.inr x; rw [dif_neg x.property],
   fun a=>by
     change Sum.elim Subtype.val Subtype.val (if h:p a then Sum.inl ⟨a,h⟩ else Sum.inr ⟨a,h⟩)=a
     by_cases ha:p a
     · rw [dif_pos ha] <;> rfl
     · rw [dif_neg ha] <;> rfl⟩

-- Actual original Perm.extendDomain is permCongr followed by sumComplement
-- subtypeCongr. This clean clone retains the same Sum.map/elimination and
-- dependent decision structure, rather than changing to a nondefeq if-only map.
def extendCF (g:Equiv.Perm A){p:B→Prop}[DecidablePred p](e:A≃Subtype p):Equiv.Perm B :=
  equivConjCF (sumComplCF p) (sumCongrCF (equivConjCF e g) (oneCF : Equiv.Perm (Subtype (fun b=>¬p b))))

theorem extendValCF (g:Equiv.Perm A){p:B→Prop}[DecidablePred p](e:A≃Subtype p)(b:B):
    (extendCF g e).toFun b=(if h:p b then (e.toFun (g.toFun (e.invFun ⟨b,h⟩))).val else b) := by
  change Sum.elim Subtype.val Subtype.val
    (Sum.map (equivConjCF e g).toFun (oneCF : Equiv.Perm (Subtype (fun b=>¬p b))).toFun
      (if h:p b then Sum.inl ⟨b,h⟩ else Sum.inr ⟨b,h⟩))=_
  by_cases hp:p b
  · simp only [dif_pos hp] <;> rfl
  · simp only [dif_neg hp] <;> rfl

theorem extendImageCF (g:Equiv.Perm A){p:B→Prop}[DecidablePred p](e:A≃Subtype p)(x:A):
    (extendCF g e).toFun (e.toFun x).val=(e.toFun (g.toFun x)).val := by
  rw [extendValCF,dif_pos (e.toFun x).property]
  change (e.toFun (g.toFun (e.invFun (e.toFun x)))).val=_
  rw [e.left_inv]

theorem embedInjCF {p:B→Prop}(e:A≃Subtype p){x y:A}(h:(e.toFun x).val=(e.toFun y).val):x=y :=
  equivInjCF e (Subtype.eq h)

-- Actual finite iteration commutes with the supplied pointwise map. Thus
-- both balanced finite forward counts transfer exactly and the existing
-- direct PA signed-gap reconstruction is applied on the target carrier.
theorem iterMapCF (f:A→A)(g:B→B)(map:A→B)(h:∀ x,map (f x)=g (map x))(n:Nat)(x:A):
    map (Nat.iterate f n x)=Nat.iterate g n (map x) := by
  induction n generalizing x with
  | zero=>rfl
  | succ n ih=>
    change map (Nat.iterate f n (f x))=Nat.iterate g n (g (map x))
    exact (ih (f x)).trans (congrArg (Nat.iterate g n) (h x))

theorem sameMapCF (f:Equiv.Perm A)(g:Equiv.Perm B)(map:A→B)(inj:Function.Injective map)
    (h:∀ x,map (f.toFun x)=g.toFun (map x))(x y:A):
    sameCF f x y↔sameCF g (map x) (map y) := by
  constructor
  · intro e;obtain ⟨a,b,eq⟩:=toBalanced f e
    exact fromBalanced g ⟨a,b,(iterMapCF f.toFun g.toFun map h a x).symm.trans
      ((congrArg map eq).trans (iterMapCF f.toFun g.toFun map h b y))⟩
  · intro e;obtain ⟨a,b,eq⟩:=toBalanced g e
    exact fromBalanced f ⟨a,b,inj ((iterMapCF f.toFun g.toFun map h a x).trans
      (eq.trans (iterMapCF f.toFun g.toFun map h b y).symm))⟩

theorem sameSubtypeCF (f:Equiv.Perm A){p:A→Prop}(h:∀ x,p (f.toFun x)↔p x)(x y:Subtype p):
    sameCF (subtypeCF f h) x y↔sameCF f x.val y.val :=
  sameMapCF (subtypeCF f h) f Subtype.val (fun _ _ eq=>Subtype.eq eq) (fun _=>rfl) x y

theorem sameExtendCF (g:Equiv.Perm A){p:B→Prop}[DecidablePred p](e:A≃Subtype p)(x y:A):
    sameCF (extendCF g e) (e.toFun x).val (e.toFun y).val↔sameCF g x y :=
  (sameMapCF g (extendCF g e) (fun x=>(e.toFun x).val)
      (fun _ _ eq=>embedInjCF e eq) (fun x=>(extendImageCF g e x).symm) x y).symm

-- Full native pointwise set-bijection type mirrors MapsTo ∧ InjOn ∧ SurjOn.
-- An arbitrary supplied predicate is not finitely specialized.
def bijOnCF (f:Equiv.Perm A)(s:A→Prop):Prop :=
  (∀ ⦃x⦄,s x→s (f.toFun x)) ∧
  (∀ ⦃x⦄,s x→∀ ⦃y⦄,s y→f.toFun x=f.toFun y→x=y) ∧
  (∀ ⦃y⦄,s y→∃ x,s x∧f.toFun x=y)

def cycleOnCF (f:Equiv.Perm A)(s:A→Prop):Prop :=
  bijOnCF f s ∧ ∀ ⦃x⦄,s x→∀ ⦃y⦄,s y→sameCF f x y

def nontrivCF (s:A→Prop):Prop := ∃ x,s x∧∃ y,s y∧x≠y

def imageCF (map:A→B)(s:A→Prop):B→Prop := fun b=>∃ a,s a∧map a=b

theorem bijInvariantCF (f:Equiv.Perm A){s:A→Prop}(h:∀ x,s (f.toFun x)↔s x):bijOnCF f s := by
  refine ⟨fun _ hx=>(h _).mpr hx,fun _ _ _ _ eq=>equivInjCF f eq,?_⟩
  intro y hy
  refine ⟨f.invFun y,?_,f.right_inv y⟩
  exact (h _).mp (Eq.mp (congrArg s (f.right_inv y).symm) hy)

theorem inverseMemCF (f:Equiv.Perm A){s:A→Prop}(h:bijOnCF f s){x:A}(hx:s x):s (f.invFun x) := by
  obtain ⟨a,ha,eq⟩:=h.2.2 hx
  have e:a=f.invFun x:=(f.left_inv a).symm.trans (congrArg f.invFun eq)
  exact e ▸ ha

theorem invariantBijCF (f:Equiv.Perm A){s:A→Prop}(h:bijOnCF f s)(x:A):s (f.toFun x)↔s x :=
  ⟨fun hx=>(f.left_inv x) ▸ inverseMemCF f h hx,fun hx=>h.1 hx⟩

theorem cycleOnInvCF (f:Equiv.Perm A){s:A→Prop}(h:cycleOnCF f s):cycleOnCF (invCF f) s := by
  refine ⟨bijInvariantCF (invCF f) (fun x=>⟨?_,?_⟩),?_⟩
  · intro hx;exact (f.right_inv x) ▸ h.1.1 hx
  · intro hx;exact inverseMemCF f h.1 hx
  · intro x hx y hy;exact (invSameCF f).mpr (h.2 hx hy)

theorem cycleOnImageCF (f:Equiv.Perm A)(g:Equiv.Perm B)(map:A→B)(inj:Function.Injective map)
    (sem:∀ x,map (f.toFun x)=g.toFun (map x)){s:A→Prop}(h:cycleOnCF f s):
    cycleOnCF g (imageCF map s) := by
  refine ⟨⟨?_,fun _ _ _ _ eq=>equivInjCF g eq,?_⟩,?_⟩
  · intro y hy
    obtain ⟨x,hx,e⟩:=hy
    exact ⟨f.toFun x,h.1.1 hx,(sem x).trans (congrArg g.toFun e)⟩
  · intro y hy
    obtain ⟨x,hx,e⟩:=hy
    obtain ⟨z,hz,ez⟩:=h.1.2.2 hx
    exact ⟨map z,⟨z,hz,rfl⟩,(sem z).symm.trans ((congrArg map ez).trans e)⟩
  · intro x hx y hy
    obtain ⟨a,ha,ea⟩:=hx
    obtain ⟨b,hb,eb⟩:=hy
    have e: sameCF g (map a) (map b):=(sameMapCF f g map inj sem a b).mp (h.2 ha hb)
    exact Eq.mp (congrArg₂ (sameCF g) ea eb) e

-- Every moved point of g is in the actual image of map in this theorem.
theorem cycleImageCF (f:Equiv.Perm A)(g:Equiv.Perm B)(map:A→B)(inj:Function.Injective map)
    (sem:∀ x,map (f.toFun x)=g.toFun (map x))
    (moved:∀ y,g.toFun y≠y→∃ x,map x=y)(h:isCycleCF f):isCycleCF g := by
  obtain ⟨a,ha,h⟩:=h
  refine ⟨map a,?_,?_⟩
  · intro e;exact ha (inj ((sem a).trans e))
  · intro y hy
    obtain ⟨b,eb⟩:=moved y hy
    have hb:f.toFun b≠b:=fun e=>hy ((congrArg g.toFun eb).symm.trans ((sem b).symm.trans ((congrArg map e).trans eb)))
    exact eb ▸ (sameMapCF f g map inj sem a b).mp (h hb)

theorem cycleOnApplyNeCF {f:Equiv.Perm A}{s:A→Prop}(h:cycleOnCF f s)(hs:nontrivCF s){a:A}(ha:s a):f.toFun a≠a := by
  obtain ⟨x,hx,y,hy,hne⟩:=hs
  intro eq
  have ex:x=a:=exact_SameCycle_eq_of_right (h.2 hx ha) eq
  have ey:y=a:=exact_SameCycle_eq_of_right (h.2 hy ha) eq
  exact hne (ex.trans ey.symm)

theorem nonfixedInvariantCF (f:Equiv.Perm A)(x:A):(f.toFun (f.toFun x)≠f.toFun x)↔f.toFun x≠x :=
  ⟨fun h e=>h (congrArg f.toFun e),fun h e=>h (equivInjCF f e)⟩

theorem cycleOnMovedCF {f:Equiv.Perm A}(h:isCycleCF f):
    cycleOnCF f (fun x=>f.toFun x≠x) :=
  ⟨bijInvariantCF f (nonfixedInvariantCF f),fun _ hx _ hy=>exact_IsCycle_sameCycle h hx hy⟩

end Peanlib.CycleDomainCore
