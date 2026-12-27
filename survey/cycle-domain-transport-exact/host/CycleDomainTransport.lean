-- Source-only draft: complete original cycle/permutation transport under
-- arbitrary supplied predicates, no Finset carrier replacement.
import CycleDomainCore
open Peanlib.SameCycleCore Peanlib.SameCycleTransport Peanlib.CycleDomainCore
namespace Peanlib.CycleDomainTransport
universe u v
set_option maxHeartbeats 0
set_option maxRecDepth 100000
variable {A:Type u}{B:Type v}{f g:Equiv.Perm A}{x y a:A}{s:A→Prop}

theorem exact_sameCycle_subtypePerm {p:A→Prop}{h:∀ x,p (f.toFun x)↔p x}{x y:Subtype p}:
    sameCF (subtypeCF f h) x y↔sameCF f x.val y.val :=
  sameSubtypeCF f h x y

theorem exact_sameCycle_extendDomain {p:B→Prop}[DecidablePred p]{e:A≃Subtype p}:
    sameCF (extendCF g e) (e.toFun x).val (e.toFun y).val↔sameCF g x y :=
  sameExtendCF g e x y

theorem exact_isCycle_inv : isCycleCF (invCF f)↔isCycleCF f :=
  ⟨fun h=>(invInvCF f) ▸ exact_IsCycle_inv h,exact_IsCycle_inv⟩

theorem exact_IsCycle_conj : isCycleCF f→isCycleCF (conjCF g f) :=
  cycleImageCF f (conjCF g f) g.toFun (fun _ _ e=>equivInjCF g e)
    (fun x=>(conjStepCF g f x).symm) (fun y _=>⟨g.invFun y,g.right_inv y⟩)

theorem exact_IsCycle_extendDomain {p:B→Prop}[DecidablePred p](e:A≃Subtype p):
    isCycleCF g→isCycleCF (extendCF g e) := by
  apply cycleImageCF g (extendCF g e) (fun x=>(e.toFun x).val)
    (fun _ _ eq=>embedInjCF e eq) (fun x=>(extendImageCF g e x).symm)
  intro y hy
  by_cases hp:p y
  · exact ⟨e.invFun ⟨y,hp⟩,congrArg Subtype.val (e.right_inv ⟨y,hp⟩)⟩
  · exact False.elim (hy ((extendValCF g e y).trans (dif_neg hp)))

theorem exact_isCycle_iff_sameCycle (hx:f.toFun x≠x):
    isCycleCF f↔∀ {y},sameCF f x y↔f.toFun y≠y := by
  constructor
  · intro h y
    exact ⟨fun e hy=>hx ((exact_SameCycle_apply_eq_self_iff e).mpr hy),
        fun hy=>exact_IsCycle_sameCycle h hx hy⟩
  · intro h
    exact ⟨x,hx,fun _ hy=>h.mpr hy⟩

theorem exact_isCycleOn_inv : cycleOnCF (invCF f) s↔cycleOnCF f s :=
  ⟨fun h=>(invInvCF f) ▸ cycleOnInvCF (invCF f) h,cycleOnInvCF f⟩

theorem exact_IsCycleOn_conj (h:cycleOnCF f s):
    cycleOnCF (conjCF g f) (imageCF g.toFun s) :=
  cycleOnImageCF f (conjCF g f) g.toFun (fun _ _ e=>equivInjCF g e)
    (fun x=>(conjStepCF g f x).symm) h

theorem exact_IsCycleOn_apply_ne {s:A→Prop}{a:A} (hf:cycleOnCF f s)(hs:nontrivCF s)(ha:s a):f.toFun a≠a :=
  cycleOnApplyNeCF hf hs ha

theorem exact_IsCycle_isCycleOn (hf:isCycleCF f):
    cycleOnCF f (fun x=>f.toFun x≠x) :=
  cycleOnMovedCF hf

theorem exact_isCycle_iff_exists_isCycleOn :
    isCycleCF f↔∃ s:A→Prop,nontrivCF s∧cycleOnCF f s∧∀ ⦃x⦄,f.toFun x≠x→s x := by
  constructor
  · intro hf
    obtain ⟨a,ha,h⟩:=hf
    exact ⟨fun x=>f.toFun x≠x,⟨f.toFun a,(nonfixedInvariantCF f a).mpr ha,a,ha,ha⟩,
       cycleOnMovedCF ⟨a,ha,h⟩,fun _ h=>h⟩
  · intro h
    obtain ⟨s,hs,hf,hmem⟩:=h
    obtain ⟨a,ha,b,hb,hab⟩:=hs
    have hs : nontrivCF s := ⟨a,ha,b,hb,hab⟩
    exact ⟨a,cycleOnApplyNeCF hf hs ha,fun _ hy=>hf.2 ha (hmem hy)⟩

theorem exact_IsCycleOn_isCycle_subtypePerm (hf:cycleOnCF f s)(hs:nontrivCF s):
    isCycleCF (subtypeCF f (invariantBijCF f hf.1)) := by
  obtain ⟨a,ha,b,hb,hab⟩:=hs
  have hs : nontrivCF s := ⟨a,ha,b,hb,hab⟩
  refine ⟨⟨a,ha⟩,?_,?_⟩
  · intro eq
    exact cycleOnApplyNeCF hf hs ha (congrArg Subtype.val eq)
  · intro b hb
    exact (sameSubtypeCF f (invariantBijCF f hf.1) ⟨a,ha⟩ b).mpr (hf.2 ha b.property)
    -- hb is not required for the stronger full original orbit-on-subtype proof.

theorem exact_IsCycleOn_subtypePerm (hf:cycleOnCF f s):
    cycleOnCF (subtypeCF f (invariantBijCF f hf.1)) (fun _=>True) :=
  ⟨bijInvariantCF _ (fun _=>⟨fun _=>True.intro,fun _=>True.intro⟩),
    fun a _ b _=>(sameSubtypeCF f (invariantBijCF f hf.1) a b).mpr (hf.2 a.2 b.2)⟩

theorem exact_IsCycleOn_of_pow {n:Nat}(hf:cycleOnCF (powCF f n) s)(h:bijOnCF f s):cycleOnCF f s :=
  ⟨h,fun _ hx _ hy=>exact_SameCycle_of_pow (hf.2 hx hy)⟩

theorem exact_IsCycleOn_of_zpow {n:Int}(hf:cycleOnCF (zpowCF f n) s)(h:bijOnCF f s):cycleOnCF f s :=
  ⟨h,fun _ hx _ hy=>exact_SameCycle_of_zpow (hf.2 hx hy)⟩

theorem exact_IsCycleOn_extendDomain {p:B→Prop}[DecidablePred p](e:A≃Subtype p)(h:cycleOnCF g s):
    cycleOnCF (extendCF g e) (imageCF (fun a=>(e.toFun a).val) s) :=
  cycleOnImageCF g (extendCF g e) (fun a=>(e.toFun a).val)
    (fun _ _ eq=>embedInjCF e eq) (fun x=>(extendImageCF g e x).symm) h

end Peanlib.CycleDomainTransport
