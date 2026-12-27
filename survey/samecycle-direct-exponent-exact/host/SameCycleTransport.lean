-- Source-only DRAFT. Full original supplied equivalence/carrier, arbitrary finite
-- signed exponent witnesses, no use of Mathlib source proofs or funext.
import SameCycleCore
open Peanlib.SameCycleCore
namespace Peanlib.SameCycleTransport
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 100000
variable {A:Type u}{f g:Equiv.Perm A}{x y z:A}

theorem exact_SameCycle_symm : sameCF f x y→sameCF f y x := symmCF f

theorem exact_sameCycle_comm : sameCF f x y↔sameCF f y x :=
  ⟨symmCF f,symmCF f⟩

theorem exact_SameCycle_trans : sameCF f x y→sameCF f y z→sameCF f x z :=
  transCF f

theorem exact_SameCycle_equivalence (f:Equiv.Perm A):Equivalence (sameCF f) :=
  ⟨reflCF f,symmCF f,transCF f⟩

theorem exact_sameCycle_inv : sameCF (invCF f) x y↔sameCF f x y :=
  invSameCF f

theorem exact_sameCycle_apply_left : sameCF f (f.toFun x) y↔sameCF f x y :=
  changeLeftCF f (oneStepCF f x)

theorem exact_sameCycle_apply_right : sameCF f x (f.toFun y)↔sameCF f x y :=
  changeRightCF f (oneStepCF f y)

theorem exact_sameCycle_symm_apply_left : sameCF f (f.invFun x) y↔sameCF f x y :=
  changeLeftCF f (invStepCF f x)

theorem exact_sameCycle_symm_apply_right : sameCF f x (f.invFun y)↔sameCF f x y :=
  changeRightCF f (invStepCF f y)

theorem exact_sameCycle_zpow_left {n:Int}:sameCF f ((zpowCF f n).toFun x) y↔sameCF f x y :=
  changeLeftCF f (signedStepCF f n x)

theorem exact_sameCycle_zpow_right {n:Int}:sameCF f x ((zpowCF f n).toFun y)↔sameCF f x y :=
  changeRightCF f (signedStepCF f n y)

theorem exact_sameCycle_pow_left {n:Nat}:sameCF f ((powCF f n).toFun x) y↔sameCF f x y :=
  changeLeftCF f (posStepCF f n x)

theorem exact_sameCycle_pow_right {n:Nat}:sameCF f x ((powCF f n).toFun y)↔sameCF f x y :=
  changeRightCF f (posStepCF f n y)

theorem exact_SameCycle_of_pow {n:Nat}:sameCF (powCF f n) x y→sameCF f x y :=
  liftRelCF f (powCF f n) (posStepCF f n)

theorem exact_SameCycle_of_zpow {n:Int}:sameCF (zpowCF f n) x y→sameCF f x y :=
  liftRelCF f (zpowCF f n) (signedStepCF f n)

theorem exact_SameCycle_apply_eq_self_iff : sameCF f x y→(f.toFun x=x↔f.toFun y=y) :=
  changeFixedCF f

-- Reverse fixed-point implication uses actual PA canonical signed inverse witness.
theorem exact_SameCycle_eq_of_right (h:sameCF f x y)(hy:f.toFun y=y):x=y :=
  (fixedOrbitCF f (symmCF f h) hy).symm

-- Conjugation of all finite iterates. This is pointwise structural, not
-- equality of arbitrary functions; same-cycle witnesses are transformed by the
-- actual PA balanced signed exponent calculations.
def conjCF (g f:Equiv.Perm A):Equiv.Perm A:=mulCF (mulCF g f) (invCF g)

theorem conjStepCF (g f:Equiv.Perm A)(x:A):(conjCF g f).toFun (g.toFun x)=g.toFun (f.toFun x) := by
  change g.toFun (f.toFun (g.invFun (g.toFun x)))=g.toFun (f.toFun x)
  rw [g.left_inv]

theorem conjIterCF (g f:Equiv.Perm A)(n:Nat)(x:A):
    Nat.iterate (conjCF g f).toFun n (g.toFun x)=g.toFun (Nat.iterate f.toFun n x) := by
  induction n generalizing x with
  | zero=>rfl
  | succ n ih=>
    change Nat.iterate (conjCF g f).toFun n ((conjCF g f).toFun (g.toFun x))=
      g.toFun (Nat.iterate f.toFun n (f.toFun x))
    rw [conjStepCF]
    exact ih (f.toFun x)

theorem conjSameOnCF (g f:Equiv.Perm A)(x y:A):
    sameCF (conjCF g f) (g.toFun x) (g.toFun y)↔sameCF f x y := by
  constructor
  · intro h
    obtain ⟨a,b,e⟩:=toBalanced (conjCF g f) h
    have ee:g.toFun (Nat.iterate f.toFun a x)=g.toFun (Nat.iterate f.toFun b y):=
      (conjIterCF g f a x).symm.trans (e.trans (conjIterCF g f b y))
    have es:Nat.iterate f.toFun a x=Nat.iterate f.toFun b y:=
      (g.left_inv _).symm.trans ((congrArg g.invFun ee).trans (g.left_inv _))
    exact fromBalanced f ⟨a,b,es⟩
  · intro h
    obtain ⟨a,b,e⟩:=toBalanced f h
    exact fromBalanced (conjCF g f) ⟨a,b,(conjIterCF g f a x).trans ((congrArg g.toFun e).trans (conjIterCF g f b y).symm)⟩

theorem exact_sameCycle_conj : sameCF (conjCF g f) x y↔sameCF f (g.invFun x) (g.invFun y) := by
  have e:=conjSameOnCF g f (g.invFun x) (g.invFun y)
  rw [g.right_inv,g.right_inv] at e
  exact e

theorem exact_SameCycle_conj : sameCF f x y→sameCF (conjCF g f) (g.toFun x) (g.toFun y) :=
  (conjSameOnCF g f x y).mpr

theorem exact_IsCycle_sameCycle (hf:isCycleCF f)(hx:f.toFun x≠x)(hy:f.toFun y≠y):sameCF f x y := by
  obtain ⟨a,ha,h⟩:=hf
  exact transCF f (symmCF f (h hx)) (h hy)

theorem exact_IsCycle_exists_zpow_eq : isCycleCF f→f.toFun x≠x→f.toFun y≠y→∃ i:Int,(zpowCF f i).toFun x=y :=
  exact_IsCycle_sameCycle

theorem exact_IsCycle_inv (hf:isCycleCF f):isCycleCF (invCF f) := by
  obtain ⟨a,ha,h⟩:=hf
  refine ⟨a,?_,?_⟩
  · intro hf
    change f.invFun a=a at hf
    exact ha ((congrArg f.toFun hf).symm.trans (f.right_inv a))
  · intro y hy
    have hy':f.toFun y≠y:=fun he=>hy (fixedInvCF f he)
    exact (invSameCF f).mpr (h hy')

end Peanlib.SameCycleTransport
