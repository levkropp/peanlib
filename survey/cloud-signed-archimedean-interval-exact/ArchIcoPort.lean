import SignedArchPort
namespace Peanlib.CloudArchIco
open Peanlib.CloudSignedArch Peanlib.CloudGroupPowerBasic Peanlib.CloudGroupPowerSignedAdd
universe u
set_option linter.unusedSectionVars false
variable {G:Type u} [g:CommGroup G] [o:LinearOrder G] [ord:IsOrderedMonoid G] [MulArchimedean G]
local instance cleanCG : CommMonoid G := g.toCommMonoid
local instance cleanG : Group G := g.toGroup
local instance cleanDivInv : DivInvMonoid G := g.toGroup.toDivInvMonoid
local instance cleanMonoid : Monoid G := g.toGroup.toDivInvMonoid.toMonoid
local instance cleanMulOne : MulOneClass G := cleanMonoid.toMulOneClass
local instance cleanMul : Mul G := cleanMulOne.toMul
local instance cleanOne : One G := cleanMulOne.toMulOne.toOne
local instance cleanOfNatOne : OfNat G 1 := ⟨cleanOne.one⟩
local instance cleanInv : Inv G := cleanDivInv.toInv
local instance cleanDiv : Div G := cleanDivInv.toDiv
local instance cleanPowInt : Pow G Int := @ZPow.toPow G cleanDivInv.toZPow
local instance cleanPartial : PartialOrder G := o.toPartialOrder
local instance cleanPre : Preorder G := o.toPartialOrder.toPreorder
local instance cleanLE : LE G := cleanPre.toLE
local instance cleanLT : LT G := cleanPre.toLT
private theorem rightLE {x y:G} (h:x≤y) (z:G) : x*z≤y*z := ord.mul_le_mul_left x y h z
private theorem rightCancel {x y z:G} (h:x*z=y*z) : x=y := by
  have h':=congrArg (fun w:G=>w*z⁻¹) h
  rw [mul_assoc,mul_assoc,mul_inv_cancel,mul_one,mul_one] at h'
  exact h'
private theorem rightLT {x y:G} (h:x<y) (z:G) : x*z<y*z :=
  lt_of_le_of_ne (rightLE h.le z) (fun e=>(ne_of_lt h) (rightCancel e))
private theorem divEq (a b:G):a/b=a*b⁻¹ := cleanDivInv.div_eq_mul_inv a b
private theorem leDivIff (a b c:G):a≤b/c ↔ a*c≤b := by
  constructor
  · intro h
    rw [divEq] at h
    have e:=rightLE h c
    rw [mul_assoc,inv_mul_cancel,mul_one] at e
    exact e
  · intro h
    have e:=rightLE h c⁻¹
    rw [mul_assoc,mul_inv_cancel,mul_one,←divEq] at e
    exact e
private theorem divLtIff (a b c:G):a/c<b ↔ a<b*c := by
  constructor
  · intro h
    rw [divEq] at h
    have e:=rightLT h c
    rw [mul_assoc,inv_mul_cancel,mul_one] at e
    exact e
  · intro h
    have e:=rightLT h c⁻¹
    rw [mul_assoc,mul_inv_cancel,mul_one,←divEq] at e
    exact e
private theorem divLeIff (a b c:G):a/c≤b ↔ a≤b*c := by
  constructor
  · intro h
    rw [divEq] at h
    have e:=rightLE h c
    rw [mul_assoc,inv_mul_cancel,mul_one] at e
    exact e
  · intro h
    have e:=rightLE h c⁻¹
    rw [mul_assoc,mul_inv_cancel,mul_one,←divEq] at e
    exact e
private theorem ltDivIff (a b c:G):a<b/c ↔ a*c<b := by
  constructor
  · intro h
    rw [divEq] at h
    have e:=rightLT h c
    rw [mul_assoc,inv_mul_cancel,mul_one] at e
    exact e
  · intro h
    have e:=rightLT h c⁻¹
    rw [mul_assoc,mul_inv_cancel,mul_one,←divEq] at e
    exact e
private theorem uniqueCongr {P Q:Int→Prop} (h:∀ k,P k↔Q k) (hex:∃! k,P k) : ∃! k,Q k := by
  obtain ⟨j,hj,hu⟩:=hex
  exact ⟨j,(h j).mp hj,fun k hk=>hu k ((h k).mpr hk)⟩
private theorem negNegCF (k:Int): -(-k)=k := by
  cases k with
  | ofNat k=>cases k <;> rfl
  | negSucc k=>rfl
private theorem uniqueNeg {P Q:Int→Prop} (h:∀ k,P (-k)↔Q k) (hex:∃! k,P k) : ∃! k,Q k := by
  obtain ⟨j,hj,hu⟩:=hex
  refine ⟨-j,(h (-j)).mp (by rw [negNegCF];exact hj),?_⟩
  intro k hk
  have e:=hu (-k) ((h k).mpr hk)
  have e':=congrArg Int.neg e
  change -(-k) = -j at e'
  rw [negNegCF] at e'
  exact e'
private def prevInt : Int→Int
  | .ofNat 0=>.negSucc 0
  | .ofNat (n+1)=>.ofNat n
  | .negSucc n=>.negSucc (n+1)
private theorem predSucc (k:Int):prevInt k+1=k := by
  cases k with
  | ofNat k=>cases k <;> rfl
  | negSucc k=>rfl
private theorem uniqueSucc {P Q:Int→Prop} (h:∀ k,P k↔Q (k+1)) (hex:∃! k,P k) : ∃! k,Q k := by
  obtain ⟨j,hj,hu⟩:=hex
  refine ⟨j+1,(h j).mp hj,?_⟩
  intro k hk
  have hh : Q (prevInt k+1):=by rw [predSucc];exact hk
  have e:=hu (prevInt k) ((h (prevInt k)).mpr hh)
  have e':=congrArg (fun z:Int=>z+1) e
  rw [predSucc] at e'
  exact e'
theorem nearDiv {a:G} (ha:1<a) (x:G):∃! k:Int,1≤x/a^k ∧ x/a^k<a := by
  apply uniqueCongr (P:=fun k=>a^k≤x ∧ x<a^(k+1)) (Q:=fun k=>1≤x/a^k ∧ x/a^k<a) _ (nearMul ha x)
  intro k
  constructor
  · intro h
    constructor
    · apply (leDivIff _ _ _).mpr
      rw [one_mul]
      exact h.1
    · apply (divLtIff _ _ _).mpr
      rw [mul_comm a (a^k),←signedAddOne]
      exact h.2
  · intro h
    have h1:1*a^k≤x:=(leDivIff _ _ _).mp h.1
    rw [one_mul] at h1
    have h2:x<a*a^k:=(divLtIff _ _ _).mp h.2
    rw [mul_comm a (a^k),←signedAddOne] at h2
    exact ⟨h1,h2⟩
theorem divIco {a:G} (ha:1<a) (b c:G):∃! m:Int,b/a^m∈Set.Ico c (c*a) := by
  apply uniqueCongr (P:=fun k=>a^k≤b/c ∧ b/c<a^(k+1)) (Q:=fun k=>b/a^k∈Set.Ico c (c*a)) _ (nearMul ha (b/c))
  intro k
  change (a^k≤b/c ∧ b/c<a^(k+1)) ↔ (c≤b/a^k ∧ b/a^k<c*a)
  have q:(c*a)*a^k = a^(k+1)*c := by
    rw [signedAddOne]
    calc (c*a)*a^k=c*(a*a^k):=mul_assoc _ _ _
      _=c*(a^k*a):=congrArg (fun z:G=>c*z) (mul_comm a (a^k))
      _=(a^k*a)*c:=mul_comm _ _
  constructor
  · intro h
    have h1 := (leDivIff _ _ _).mp h.1
    have h2 := (divLtIff _ _ _).mp h.2
    refine ⟨(leDivIff _ _ _).mpr ?_,(divLtIff _ _ _).mpr ?_⟩
    · rw [mul_comm c (a^k)];exact h1
    · rw [q];exact h2
  · intro h
    have h1 := (leDivIff _ _ _).mp h.1
    have h2 := (divLtIff _ _ _).mp h.2
    refine ⟨(leDivIff _ _ _).mpr ?_,(divLtIff _ _ _).mpr ?_⟩
    · rw [mul_comm (a^k) c];exact h1
    · rw [q] at h2;exact h2
theorem mulIco {a:G} (ha:1<a) (b c:G):∃! m:Int,b*a^m∈Set.Ico c (c*a) := by
  apply uniqueNeg (P:=fun k=>b/a^k∈Set.Ico c (c*a)) (Q:=fun k=>b*a^k∈Set.Ico c (c*a)) _ (divIco ha b c)
  intro k
  rw [divEq,negSignedPower,inv_inv]
theorem mulIoc {a:G} (ha:1<a) (b c:G):∃! m:Int,b*a^m∈Set.Ioc c (c*a) := by
  apply uniqueSucc (P:=fun k=>a^k≤c/b ∧ c/b<a^(k+1)) (Q:=fun k=>b*a^k∈Set.Ioc c (c*a)) _ (nearMul ha (c/b))
  intro k
  change (a^k≤c/b ∧ c/b<a^(k+1)) ↔ (c<b*a^(k+1) ∧ b*a^(k+1)≤c*a)
  constructor
  · intro h
    have h1: c<a^(k+1)*b:=(divLtIff c (a^(k+1)) b).mp h.2
    have h2:a^k*b≤c:=(leDivIff (a^k) c b).mp h.1
    have h3:=rightLE h2 a
    rw [mul_comm (a^k) b,mul_assoc,←signedAddOne] at h3
    rw [mul_comm (a^(k+1)) b] at h1
    exact ⟨h1,h3⟩
  · intro h
    have h1 := h.1
    rw [mul_comm b (a^(k+1))] at h1
    have h2:=rightLE h.2 a⁻¹
    rw [mul_assoc c a a⁻¹,mul_inv_cancel,mul_one] at h2
    rw [signedAddOne,←mul_assoc b (a^k) a,mul_assoc (b*a^k) a a⁻¹,mul_inv_cancel,mul_one,mul_comm b (a^k)] at h2
    exact ⟨(leDivIff _ _ _).mpr h2,(divLtIff _ _ _).mpr h1⟩
theorem divIoc {a:G} (ha:1<a) (b c:G):∃! m:Int,b/a^m∈Set.Ioc c (c*a) := by
  apply uniqueNeg (P:=fun k=>b*a^k∈Set.Ioc c (c*a)) (Q:=fun k=>b/a^k∈Set.Ioc c (c*a)) _ (mulIoc ha b c)
  intro k
  rw [negSignedPower,divEq]
end Peanlib.CloudArchIco
