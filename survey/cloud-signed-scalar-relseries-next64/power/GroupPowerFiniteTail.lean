import GroupPowerSignedAddPort
namespace Peanlib.CloudGroupPowerFiniteTail
open Peanlib.CloudGroupPower Peanlib.CloudGroupPowerBasic Peanlib.CloudGroupPowerSignedAdd
open Peanlib.CloudNatCastMapPrime
universe u
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false

section Group
variable {G : Type u} [g : Group G]
local instance cleanDivInv : DivInvMonoid G := g.toDivInvMonoid
local instance cleanMonoid : Monoid G := g.toDivInvMonoid.toMonoid
local instance cleanMulOne : MulOneClass G := g.toDivInvMonoid.toMonoid.toMulOneClass
local instance cleanOne : One G := g.toDivInvMonoid.toMonoid.toMulOneClass.toOne
local instance cleanMul : Mul G := g.toDivInvMonoid.toMonoid.toMulOneClass.toMul
local instance cleanInv : Inv G := g.toDivInvMonoid.toInv
local instance cleanPowInt : Pow G Int := @ZPow.toPow G g.toDivInvMonoid.toZPow
local instance cleanPowNat : Pow G Nat := @NPow.toPow G g.toDivInvMonoid.toMonoid.toNPow

private theorem invOneCF : (1:G)⁻¹=1 := g.toDivisionMonoid.inv_eq_of_mul 1 1 (one_mul _)
private theorem invInvCF (a:G) : a⁻¹⁻¹=a := g.toDivisionMonoid.toInvolutiveInv.inv_inv a

theorem natAbsPowerOne {G : Type u} [g : Group G] {a : G} {n : Int} : a^n.natAbs=1↔a^n=1 := by
  cases n with
  | ofNat k =>
    change a^k=1 ↔ a^(k:Int)=1
    rw [natCastZPower]
  | negSucc k =>
    change a^k.succ=1 ↔ a^(Int.negSucc k)=1
    rw [negSuccZPower]
    exact ⟨fun h=>(congrArg Inv.inv h).trans invOneCF,fun h=>(invInvCF (a^k.succ)).symm.trans ((congrArg Inv.inv h).trans invOneCF)⟩

theorem rotateSignedPower (a b : G) (n : Int) : (a*b)^n*a=a*(b*a)^n := by
  cases n with
  | ofNat k =>
    change (a*b)^(k:Int)*a=a*(b*a)^(k:Int)
    rw [natCastZPower,natCastZPower]
    exact rotatePower a b k
  | negSucc k =>
    rw [negSuccZPower,negSuccZPower]
    have e := congrArg (fun x:G=>((a*b)^k.succ)⁻¹*x*((b*a)^k.succ)⁻¹) (rotatePower a b k.succ)
    rw [inv_mul_cancel_left,←mul_assoc ((a*b)^k.succ)⁻¹ a ((b*a)^k.succ),mul_inv_cancel_right] at e
    exact e.symm

theorem signedInductionLeft {G : Type u} [g : Group G] {a : G} {P : G→Prop} (h1:P 1)
    (hm:∀ x,P x→P (a*x)) (hi:∀ x,P x→P (a⁻¹*x)) (n:Int) : P (a^n) := by
  have hp : ∀ k:Nat, P (a^k) := by
    intro k
    refine propagate (fun k=>P (a^k)) ?_ ?_ k
    · rw [pow_zero]; exact h1
    · intro k h; rw [leftSucc]; exact hm _ h
  have hn : ∀ k:Nat, P (a⁻¹^k) := by
    intro k
    refine propagate (fun k=>P (a⁻¹^k)) ?_ ?_ k
    · rw [pow_zero]; exact h1
    · intro k h; rw [leftSucc]; exact hi _ h
  cases n with
  | ofNat k =>
    change P (a^(k:Int))
    rw [natCastZPower]; exact hp k
  | negSucc k => rw [negSuccZPower,←invNatPower]; exact hn k.succ

theorem signedInductionRight {G : Type u} [g : Group G] {a : G} {P : G→Prop} (h1:P 1)
    (hm:∀ x,P x→P (x*a)) (hi:∀ x,P x→P (x*a⁻¹)) (n:Int) : P (a^n) := by
  have hp : ∀ k:Nat, P (a^k) := by
    intro k
    refine propagate (fun k=>P (a^k)) ?_ ?_ k
    · rw [pow_zero]; exact h1
    · intro k h; rw [pow_succ]; exact hm _ h
  have hn : ∀ k:Nat, P (a⁻¹^k) := by
    intro k
    refine propagate (fun k=>P (a⁻¹^k)) ?_ ?_ k
    · rw [pow_zero]; exact h1
    · intro k h; rw [pow_succ]; exact hi _ h
  cases n with
  | ofNat k =>
    change P (a^(k:Int))
    rw [natCastZPower]; exact hp k
  | negSucc k => rw [negSuccZPower,←invNatPower]; exact hn k.succ
end Group

section AddGroup
variable {G : Type u} [g : AddGroup G]
local instance cleanSubNeg : SubNegMonoid G := g.toSubNegMonoid
local instance cleanAddMonoid : AddMonoid G := g.toAddMonoid
local instance cleanNeg : Neg G := g.toSubNegMonoid.toNeg
local instance cleanZero : Zero G := g.toAddMonoid.toZero
local instance cleanAddZero : AddZeroClass G := g.toAddMonoid.toAddZeroClass
local instance cleanAdd : Add G := g.toAddMonoid.toAddZeroClass.toAdd

private theorem negZeroCF : -(0:G)=0 := g.toSubtractionMonoid.neg_eq_of_add 0 0 (zero_add _)
private theorem negNegCF (a:G) : - -a=a := g.toSubtractionMonoid.toInvolutiveNeg.neg_neg a

private theorem negNatScalar (a:G) (k:Nat) : k • (-a)= -(k • a) := by
  refine propagate (fun k=>k • (-a)= -(k • a)) ?_ ?_ k
  · rw [zero_nsmul,zero_nsmul,negZeroCF]
  · intro k h
    rw [scalarSuccLeft (-a) k,succ_nsmul a k,h,g.toSubtractionMonoid.neg_add_rev]

theorem natAbsScalarZero {G : Type u} [g : AddGroup G] {a:G} {n:Int} : n.natAbs • a=0↔n • a=0 := by
  cases n with
  | ofNat k =>
    change k • a=0 ↔ (k:Int) • a=0
    rw [natCastScalar]
  | negSucc k =>
    change k.succ • a=0 ↔ Int.negSucc k • a=0
    rw [negSuccScalar]
    exact ⟨fun h=>(congrArg Neg.neg h).trans negZeroCF, fun h=>(negNegCF (k.succ • a)).symm.trans ((congrArg Neg.neg h).trans negZeroCF)⟩

theorem rotateSignedScalar (a b:G) (n:Int) : n • (a+b)+a=a+n • (b+a) := by
  cases n with
  | ofNat k =>
    change (k:Int) • (a+b)+a=a+(k:Int) • (b+a)
    rw [natCastScalar,natCastScalar]
    exact rotateScalar a b k
  | negSucc k =>
    rw [negSuccScalar,negSuccScalar]
    have e := congrArg (fun x:G=> -(k.succ • (a+b))+x+ -(k.succ • (b+a))) (rotateScalar a b k.succ)
    rw [neg_add_cancel_left,←add_assoc (-(k.succ • (a+b))) a (k.succ • (b+a)),add_neg_cancel_right] at e
    exact e.symm

theorem signedScalarInductionLeft {G : Type u} [g : AddGroup G] {a:G} {P:G→Prop} (h0:P 0)
    (hm:∀ x,P x→P (a+x)) (hi:∀ x,P x→P (-a+x)) (n:Int) : P (n • a) := by
  have hp : ∀ k:Nat, P (k • a) := by
    intro k
    refine propagate (fun k=>P (k • a)) ?_ ?_ k
    · rw [zero_nsmul]; exact h0
    · intro k h; rw [scalarSuccLeft]; exact hm _ h
  have hn : ∀ k:Nat, P (k • (-a)) := by
    intro k
    refine propagate (fun k=>P (k • (-a))) ?_ ?_ k
    · rw [zero_nsmul]; exact h0
    · intro k h; rw [scalarSuccLeft]; exact hi _ h
  cases n with
  | ofNat k =>
    change P ((k:Int) • a)
    rw [natCastScalar]; exact hp k
  | negSucc k => rw [negSuccScalar,←negNatScalar]; exact hn k.succ

theorem signedScalarInductionRight {G : Type u} [g : AddGroup G] {a:G} {P:G→Prop} (h0:P 0)
    (hm:∀ x,P x→P (x+a)) (hi:∀ x,P x→P (x + (-a))) (n:Int) : P (n • a) := by
  have hp : ∀ k:Nat, P (k • a) := by
    intro k
    refine propagate (fun k=>P (k • a)) ?_ ?_ k
    · rw [zero_nsmul]; exact h0
    · intro k h; rw [succ_nsmul]; exact hm _ h
  have hn : ∀ k:Nat, P (k • (-a)) := by
    intro k
    refine propagate (fun k=>P (k • (-a))) ?_ ?_ k
    · rw [zero_nsmul]; exact h0
    · intro k h; rw [succ_nsmul]; exact hi _ h
  cases n with
  | ofNat k =>
    change P ((k:Int) • a)
    rw [natCastScalar]; exact hp k
  | negSucc k => rw [negSuccScalar,←negNatScalar]; exact hn k.succ
end AddGroup
end Peanlib.CloudGroupPowerFiniteTail
