import AddConstPort
import AddArchPort
namespace Peanlib.CloudAddConstArch
open Peanlib.CloudAddConst Peanlib.CloudNatCastMapPrime Peanlib.CloudAddArch
universe u v w
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
variable {F:Type u} {G:Type v} {H:Type w} [FunLike F G H] {a:G} {b:H}
variable [g:AddCommGroup G] [o:LinearOrder G]
local instance (priority:=4000) gPart : PartialOrder G := o.toPartialOrder
local instance (priority:=4000) gPre : Preorder G := gPart.toPreorder
local instance (priority:=4000) gLE : LE G := gPre.toLE
local instance (priority:=4000) gLT : LT G := gPre.toLT
local instance (priority:=4000) gSub : Sub G := g.toAddGroup.toSubNegMonoid.toSub
local instance (priority:=4000) gNeg : Neg G := g.toAddGroup.toSubNegMonoid.toNeg
local instance (priority:=4000) gZero : Zero G := g.toAddCommMonoid.toAddMonoid.toAddZeroClass.toZero
local instance (priority:=4000) gZ : ZSMul G := g.toAddGroup.toSubNegMonoid.toZSMul
variable [ord:IsOrderedAddMonoid G] [Archimedean G] [h:AddGroup H]
local instance (priority:=4000) hSub : Sub H := h.toSubNegMonoid.toSub
local instance (priority:=4000) hNeg : Neg H := h.toSubNegMonoid.toNeg
local instance (priority:=4000) hZero : Zero H := h.toAddMonoid.toAddZeroClass.toZero
local instance (priority:=4000) hZ : ZSMul H := h.toSubNegMonoid.toZSMul
private theorem rightLE {x y:G} (he:x≤y) (z:G) : x+z≤y+z := ord.add_le_add_left x y he z
private theorem rightCancel {x y z:G} (he:x+z=y+z) : x=y := by
  have e:=congrArg (fun t:G=>t+(-z)) he
  rw [add_neg_cancel_right,add_neg_cancel_right] at e;exact e
private theorem rightLT {x y:G} (he:x<y) (z:G) : x+z<y+z :=
  lt_of_le_of_ne (rightLE he.le z) (fun e=>(ne_of_lt he) (rightCancel e))
private theorem natNNonneg {a:G} (ha:0≤a) (n:Nat) : 0≤n•a := by
  refine propagate (fun k=>0≤k•a) ?_ ?_ n
  · rw [zero_nsmul]
  · intro k ih
    rw [succ_nsmul]
    have q:=rightLE ih a
    rw [zero_add] at q
    exact le_trans ha q
private theorem baseLe {a:G} (ha:0≤a) (l:G) (n:Nat) : l+a≤l+(n+1)•a := by
  have q:=rightLE (natNNonneg ha n) (l+a)
  rw [zero_add,←add_assoc,add_comm (n•a) l,add_assoc,←succ_nsmul] at q
  exact q
theorem relMap [AddConstMapClass F G H a b] {f:F} {R:H→H→Prop} [tr:IsTrans H R]
    [cv:CovariantClass H H (fun x y=>y+x) R] (ha:0<a) {l:G}
    (hf:∀ x∈Set.Icc l (l+a),∀ y∈Set.Icc l (l+a),x<y→R (f x) (f y)) :
    ∀ x y:G,x<y→R (f x) (f y) := by
  intro x y hxy
  obtain ⟨k,hk,_⟩:=subIco ha x l
  let u:=x-k•a
  let v:=y-k•a
  have hu : l≤u ∧ u<l+a:=hk
  have huv:u<v:=by
    unfold u v
    rw [sub_eq_add_neg,sub_eq_add_neg]
    exact rightLT hxy _
  have pref:∀ n:Nat,∀ y:G,u<y→y≤l+(n+1)•a→R (f u) (f y) := by
    intro n
    refine propagate (fun q=>∀ y:G,u<y→y≤l+(q+1)•a→R (f u) (f y)) ?_ ?_ n
    · intro y hy hyb
      change y≤l+(1:Nat)•a at hyb
      rw [one_nsmul] at hyb
      exact hf _ ⟨hu.1,hu.2.le⟩ _ ⟨le_trans hu.1 hy.le,hyb⟩ hy
    · intro n ih y hy hyb
      let p:=l+(n+1)•a
      have pp: l+a≤p:=baseLe ha.le l n
      have up:u<p:=lt_of_lt_of_le hu.2 pp
      cases o.toDecidableLE y p with
      | isTrue yp=>exact ih y hy yp
      | isFalse yp=>
        have py:p<y:=(lt_iff_le_not_ge).mpr ⟨(le_total p y).elim id (fun he=>False.elim (yp he)),yp⟩
        have r1:=ih p up (le_refl _)
        let t:=y-(n+1)•a
        have llt:l<t:=by
          have e:=rightLT py (-((n+1)•a))
          change (l+(n+1)•a)+(-((n+1)•a))<y+(-((n+1)•a)) at e
          rw [add_neg_cancel_right,←sub_eq_add_neg] at e
          exact e
        have tub:t≤l+a:=by
          have e:=rightLE hyb (-((n+1)•a))
          change y+(-((n+1)•a))≤(l+(n.succ+1)•a)+(-((n+1)•a)) at e
          have ee:(l+(n.succ+1)•a)+(-((n+1)•a))=l+a:=by
            rw [AddMonoid.nsmul_succ n.succ a]
            change (l+((n+1)•a+a))+(-((n+1)•a))=l+a
            rw [add_comm ((n+1)•a) a,←add_assoc,add_neg_cancel_right]
          rw [←sub_eq_add_neg,ee] at e
          exact e
        have hl : l∈Set.Icc l (l+a):=⟨le_refl _,by
          have e:=rightLE ha.le l
          rw [zero_add,add_comm a l] at e
          exact e⟩
        have r2:=cv.elim ((n+1)•b) (hf l hl t ⟨llt.le,tub⟩ llt)
        have e1:=addNatSMul (a:=a) (b:=b) f l (n+1)
        have e2:=addNatSMul (a:=a) (b:=b) f t (n+1)
        rw [←e1,←e2] at r2
        change R (f p) (f (t+(n+1)•a)) at r2
        unfold t at r2
        rw [sub_add_cancel] at r2
        exact tr.trans _ _ _ r1 r2
  obtain ⟨n,hn⟩:=Archimedean.arch (v-l) ha
  have vu:v≤l+(n+1)•a:=by
    have e:=rightLE hn l
    rw [sub_add_cancel,add_comm (n•a) l] at e
    apply le_trans e
    have q:=rightLE ha.le (l+n•a)
    rw [zero_add,add_comm a,add_assoc,←succ_nsmul] at q
    exact q
  have r:=pref n v huv vu
  have r':=cv.elim (k•b) r
  rw [←addZSMul (a:=a) (b:=b) f u k,←addZSMul (a:=a) (b:=b) f v k] at r'
  unfold u v at r'
  rw [sub_add_cancel,sub_add_cancel] at r'
  exact r'
end Peanlib.CloudAddConstArch
namespace Peanlib.CloudAddConstArch
universe u v w
variable {F:Type u} {G:Type v} {H:Type w} [FunLike F G H] {a:G} {b:H}
variable [g:AddCommGroup G] [o:LinearOrder G]
local instance (priority:=4000) gPartW : PartialOrder G := o.toPartialOrder
local instance (priority:=4000) gPreW : Preorder G := gPartW.toPreorder
local instance (priority:=4000) gLEW : LE G := gPreW.toLE
local instance (priority:=4000) gLTW : LT G := gPreW.toLT
local instance (priority:=4000) gZeroW : Zero G := g.toAddCommMonoid.toAddMonoid.toAddZeroClass.toZero
variable [ord:IsOrderedAddMonoid G] [Archimedean G]
variable [h:AddCommGroup H] [p:PartialOrder H]
local instance (priority:=4000) hPreW : Preorder H := p.toPreorder
local instance (priority:=4000) hLEW : LE H := hPreW.toLE
local instance (priority:=4000) hLTW : LT H := hPreW.toLT
local instance (priority:=4000) hNegW : Neg H := h.toAddGroup.toSubNegMonoid.toNeg
variable [ordH:IsOrderedAddMonoid H]
private theorem rightLEH {x y:H} (e:x≤y) (z:H) : x+z≤y+z := ordH.add_le_add_left x y e z
private theorem rightLTH {x y:H} (e:x<y) (z:H) : x+z<y+z := by
  apply lt_of_le_of_ne (rightLEH e.le z)
  intro he
  have q:=congrArg (fun t:H=>t+(-z)) he
  rw [add_neg_cancel_right,add_neg_cancel_right] at q
  exact (ne_of_lt e) q
theorem monoIcc [AddConstMapClass F G H a b] {f:F} (ha:0<a) (l:G) :
    Monotone f ↔ MonotoneOn f (Set.Icc l (l+a)) := by
  constructor
  · intro hm x hx y hy hxy; exact hm hxy
  · intro hm x y hxy
    letI : IsTrans H (fun x y:H=>x≤y) := ⟨fun _ _ _ e j=>le_trans e j⟩
    letI : CovariantClass H H (fun x y:H=>y+x) (fun x y:H=>x≤y) := ⟨fun z _ _ e=>rightLEH e z⟩
    cases o.toDecidableLE y x with
    | isTrue e=>exact le_of_eq (congrArg (fun z:G=>f z) (le_antisymm hxy e))
    | isFalse e=>
      exact relMap (R:=fun x y:H=>x≤y) ha (fun x hx y hy hlt=>hm hx hy hlt.le) x y ((lt_iff_le_not_ge).mpr ⟨hxy,e⟩)
theorem antiIcc [AddConstMapClass F G H a b] {f:F} (ha:0<a) (l:G) :
    Antitone f ↔ AntitoneOn f (Set.Icc l (l+a)) := by
  constructor
  · intro hm x hx y hy hxy; exact hm hxy
  · intro hm x y hxy
    letI : IsTrans H (fun x y:H=>y≤x) := ⟨fun _ _ _ e j=>le_trans j e⟩
    letI : CovariantClass H H (fun x y:H=>y+x) (fun x y:H=>y≤x) := ⟨fun z _ _ e=>rightLEH e z⟩
    cases o.toDecidableLE y x with
    | isTrue e=>exact le_of_eq (congrArg (fun z:G=>f z) (le_antisymm e hxy))
    | isFalse e=>
      exact relMap (R:=fun x y:H=>y≤x) ha (fun x hx y hy hlt=>hm hx hy hlt.le) x y ((lt_iff_le_not_ge).mpr ⟨hxy,e⟩)
theorem strictMonoIcc [AddConstMapClass F G H a b] {f:F} (ha:0<a) (l:G) :
    StrictMono f ↔ StrictMonoOn f (Set.Icc l (l+a)) := by
  constructor
  · intro hm x hx y hy hxy; exact hm hxy
  · intro hm
    letI : IsTrans H (fun x y:H=>x<y) := ⟨fun _ _ _ e j=>lt_trans e j⟩
    letI : CovariantClass H H (fun x y:H=>y+x) (fun x y:H=>x<y) := ⟨fun z _ _ e=>rightLTH e z⟩
    exact relMap (R:=fun x y:H=>x<y) ha (fun x hx y hy hlt=>hm hx hy hlt)
theorem strictAntiIcc [AddConstMapClass F G H a b] {f:F} (ha:0<a) (l:G) :
    StrictAnti f ↔ StrictAntiOn f (Set.Icc l (l+a)) := by
  constructor
  · intro hm x hx y hy hxy; exact hm hxy
  · intro hm
    letI : IsTrans H (fun x y:H=>y<x) := ⟨fun _ _ _ e j=>lt_trans j e⟩
    letI : CovariantClass H H (fun x y:H=>y+x) (fun x y:H=>y<x) := ⟨fun z _ _ e=>rightLTH e z⟩
    exact relMap (R:=fun x y:H=>y<x) ha (fun x hx y hy hlt=>hm hx hy hlt)
end Peanlib.CloudAddConstArch
#print axioms Peanlib.CloudAddConstArch.relMap

#print axioms Peanlib.CloudAddConstArch.monoIcc
#print axioms Peanlib.CloudAddConstArch.antiIcc
#print axioms Peanlib.CloudAddConstArch.strictMonoIcc
#print axioms Peanlib.CloudAddConstArch.strictAntiIcc
