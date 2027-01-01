import AntiReach
import Mathlib.Algebra.Ring.NegOnePow
namespace Peanlib.CloudSignedAnti
open Peanlib.CloudNatCastMapPrime Peanlib.CloudAntiReach
universe u v w
set_option maxHeartbeats 0
-- Explicit primitive Nat associativity (the convenience theorem carries propext).
theorem natMulAssocCF (a b c:Nat):a*b*c=a*(b*c) := by
  induction c with
  | zero=>rw [Nat.mul_zero,Nat.mul_zero,Nat.mul_zero]
  | succ c ih=>rw [Nat.mul_succ (a*b) c,Nat.mul_succ b c,Nat.mul_add,ih]

-- Independently proved signed constructor arithmetic from the public v146 support.
theorem intMulComm (a b : Int) : Int.mul a b=Int.mul b a := by
  cases a with
  | ofNat a =>
    cases b with
    | ofNat b => exact congrArg Int.ofNat (Nat.mul_comm a b)
    | negSucc b => exact congrArg Int.negOfNat (Nat.mul_comm a b.succ)
  | negSucc a =>
    cases b with
    | ofNat b => exact congrArg Int.negOfNat (Nat.mul_comm a.succ b)
    | negSucc b => exact congrArg Int.ofNat (Nat.mul_comm a.succ b.succ)

theorem negNegOfNat (n : Nat) : Int.neg (Int.negOfNat n) = Int.ofNat n := by
  cases n <;> rfl

theorem intMulNeg (a b : Int) : Int.mul a (Int.neg b)=Int.neg (Int.mul a b) := by
  cases a with
  | ofNat a =>
    cases b with
    | ofNat b =>
      cases b with
      | zero =>
        change Int.ofNat (a*0)=Int.neg (Int.ofNat (a*0))
        rw [Nat.mul_zero]; rfl
      | succ b => rfl
    | negSucc b => exact (negNegOfNat (a*b.succ)).symm
  | negSucc a =>
    cases b with
    | ofNat b =>
      cases b with
      | zero =>
        change Int.negOfNat (a.succ*0)=Int.neg (Int.negOfNat (a.succ*0))
        rw [Nat.mul_zero]; rfl
      | succ b => exact (negNegOfNat (a.succ*b.succ)).symm
    | negSucc b => rfl

theorem intNegMul (a b : Int) : Int.mul (Int.neg a) b=Int.neg (Int.mul a b) :=
  (intMulComm _ _).trans ((intMulNeg b a).trans (congrArg Int.neg (intMulComm b a)))

theorem intMulOne (a : Int) : Int.mul a 1 = a := by
  cases a with
  | ofNat a => exact congrArg Int.ofNat (Nat.mul_one a)
  | negSucc a => exact congrArg Int.negOfNat (Nat.mul_one a.succ)

theorem intAssocPos (a b c : Nat) :
    Int.mul (Int.mul (Int.ofNat a) (Int.ofNat b)) (Int.ofNat c) =
    Int.mul (Int.ofNat a) (Int.mul (Int.ofNat b) (Int.ofNat c)) :=
  congrArg Int.ofNat (natMulAssocCF a b c)

theorem assocNegLeft {a b c : Int}
    (h : Int.mul (Int.mul a b) c=Int.mul a (Int.mul b c)) :
    Int.mul (Int.mul (Int.neg a) b) c=Int.mul (Int.neg a) (Int.mul b c) :=
  (congrArg (fun z => Int.mul z c) (intNegMul a b)).trans
    ((intNegMul (Int.mul a b) c).trans ((congrArg Int.neg h).trans (intNegMul a (Int.mul b c)).symm))

theorem assocNegMid {a b c : Int}
    (h : Int.mul (Int.mul a b) c=Int.mul a (Int.mul b c)) :
    Int.mul (Int.mul a (Int.neg b)) c=Int.mul a (Int.mul (Int.neg b) c) :=
  (congrArg (fun z => Int.mul z c) (intMulNeg a b)).trans
    ((intNegMul (Int.mul a b) c).trans
      ((congrArg Int.neg h).trans
        ((intMulNeg a (Int.mul b c)).symm.trans
          (congrArg (Int.mul a) (intNegMul b c).symm))))

theorem assocNegRight {a b c : Int}
    (h : Int.mul (Int.mul a b) c=Int.mul a (Int.mul b c)) :
    Int.mul (Int.mul a b) (Int.neg c)=Int.mul a (Int.mul b (Int.neg c)) :=
  (intMulNeg (Int.mul a b) c).trans
    ((congrArg Int.neg h).trans
      ((intMulNeg a (Int.mul b c)).symm.trans
        (congrArg (Int.mul a) (intMulNeg b c).symm)))

theorem intMulAssoc (a b c : Int) : Int.mul (Int.mul a b) c=Int.mul a (Int.mul b c) := by
  cases a with
  | ofNat a =>
    cases b with
    | ofNat b =>
      cases c with
      | ofNat c => exact intAssocPos a b c
      | negSucc c => exact assocNegRight (intAssocPos a b c.succ)
    | negSucc b =>
      cases c with
      | ofNat c => exact assocNegMid (intAssocPos a b.succ c)
      | negSucc c => exact assocNegRight (assocNegMid (intAssocPos a b.succ c.succ))
  | negSucc a =>
    cases b with
    | ofNat b =>
      cases c with
      | ofNat c => exact assocNegLeft (intAssocPos a.succ b c)
      | negSucc c => exact assocNegRight (assocNegLeft (intAssocPos a.succ b c.succ))
    | negSucc b =>
      cases c with
      | ofNat c => exact assocNegMid (assocNegLeft (intAssocPos a.succ b.succ c))
      | negSucc c => exact assocNegRight (assocNegMid (assocNegLeft (intAssocPos a.succ b.succ c.succ)))


theorem intOneMulCF (a:Int):Int.mul (Int.ofNat 1) a=a := (intMulComm _ _).trans (intMulOne a)

private theorem subAdd : ∀ a b:Nat,a≤b→b-a+a=b
  | 0,b,_=>by rw [Nat.sub_zero,Nat.add_zero]
  | a+1,0,h=>False.elim (Nat.not_succ_le_zero _ h)
  | a+1,b+1,h=>by rw [Nat.succ_sub_succ_eq_sub,Nat.add_succ,subAdd a b (Nat.le_of_succ_le_succ h)]
private theorem fmSplitFuel (m:Nat) (hm:0<m) (fuel n:Nat) (hn:n<fuel) : m*Nat.div.go m hm fuel n hn+Nat.modCore.go m hm fuel n hn=n := by
  induction fuel generalizing n with
  | zero=>exact False.elim (Nat.not_lt_zero _ hn)
  | succ k ih=>
    rw [Nat.div.go,Nat.modCore.go]
    by_cases h:m≤n
    · rw [dif_pos h,dif_pos h,Nat.mul_succ,Nat.add_comm (_*_),Nat.add_assoc]
      exact (congrArg (Nat.add m) (ih _ (Nat.div_rec_fuel_lemma hm h hn))).trans ((Nat.add_comm _ _).trans (subAdd _ _ h))
    · rw [dif_neg h,dif_neg h];exact Nat.zero_add _
private theorem fmSplitCore {m:Nat} (hm:0<m) (n:Nat) : m*(n/m)+Nat.modCore n m=n := by
  change m*Nat.div n m+Nat.modCore n m=n
  unfold Nat.div Nat.modCore
  rw [dif_pos hm,dif_pos hm]
  exact fmSplitFuel m hm _ n _
private theorem fmRemSmallCF {m n:Nat} (h:n<m) : Nat.modCore n m=n := by
  have hm:0<m:=Nat.lt_of_le_of_lt (Nat.zero_le n) h
  unfold Nat.modCore
  rw [dif_pos hm,Nat.modCore.go,dif_neg (Nat.not_le_of_lt h)]
private theorem fmSplitNat {m:Nat} (hm:0<m) (n:Nat) : m*(n/m)+n%m=n := by
  have e:n%m=Nat.modCore n m:=by
    cases n with
    | zero=>exact (fmRemSmallCF hm).symm
    | succ n=>
      change (if m≤n.succ then Nat.modCore n.succ m else n.succ)=_
      by_cases h:m≤n.succ
      · exact if_pos h
      · exact (if_neg h).trans (fmRemSmallCF (Nat.lt_of_not_ge h)).symm
  exact (congrArg (Nat.add (m*(n/m))) e).trans (fmSplitCore hm n)

private theorem remUnique (a b r s:Nat) (hr:r<2) (hs:s<2) (e:2*a+r=2*b+s) : r=s := by
  have notLT : ∀ a b r s:Nat, r<2 → a<b → 2*a+r≠2*b+s := by
    intro a b r s hr hab he
    have h0 : 2*a+r<2*a+2 := Nat.add_lt_add_left hr _
    have h1 : 2*a+2≤2*b := (Nat.mul_succ 2 a) ▸ Nat.mul_le_mul_left 2 hab
    have h2 : 2*b≤2*b+s := Nat.le_add_right _ _
    exact Nat.lt_irrefl _ (he ▸ Nat.lt_of_lt_of_le h0 (Nat.le_trans h1 h2))
  cases Nat.lt_trichotomy a b with
  | inl h=>exact False.elim (notLT a b r s hr h e)
  | inr h=>
    cases h with
    | inl h=>
      subst b
      cases Nat.lt_trichotomy r s with
      | inl h=>exact False.elim (Nat.lt_irrefl _ (e ▸ Nat.add_lt_add_left h (2*a)))
      | inr h=>cases h with
        | inl h=>exact h
        | inr h=>exact False.elim (Nat.lt_irrefl _ (e.symm ▸ Nat.add_lt_add_left h (2*a)))
    | inr h=>exact False.elim (notLT b a s r hs h e.symm)
private theorem parityNext (k:Nat) : (k%2=0 ∧ k.succ%2=1) ∨ (k%2=1 ∧ k.succ%2=0) := by
  have lt:=Nat.mod_lt k (Nat.succ_pos 1)
  have E:=fmSplitNat (m:=2) (Nat.succ_pos 1) k
  have F:=fmSplitNat (m:=2) (Nat.succ_pos 1) k.succ
  cases h:k%2 with
  | zero=>
    left
    rw [h,Nat.add_zero] at E
    exact ⟨rfl,remUnique _ _ _ 1 (Nat.mod_lt _ (Nat.succ_pos 1)) (by decide)
      (F.trans (congrArg Nat.succ E.symm))⟩
  | succ r=>
    cases r with
    | zero=>
      right
      rw [h] at E
      exact ⟨rfl,remUnique _ _ _ 0 (Nat.mod_lt _ (Nat.succ_pos 1)) (by decide)
        (F.trans ((congrArg Nat.succ E.symm).trans (by rw [Nat.mul_succ,Nat.add_zero])))⟩
    | succ r=>
      rw [h] at lt
      exact False.elim (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))) lt)
private theorem negNatMulNegSuccCF (a b:Nat) : Int.negOfNat a * Int.negSucc b=Int.ofNat (a*b.succ) := by
  cases a with
  | zero=>change Int.negOfNat (0*b.succ)=Int.ofNat (0*b.succ); rw [Nat.zero_mul]; rfl
  | succ a=>rfl
private theorem intPowSucc (n:Nat)(a:Int) : Int.pow a n.succ=Int.pow a n*a := by
  cases a with
  | ofNat a=>rfl
  | negSucc a=>
    change (if n.succ%2=0 then Int.ofNat (Nat.pow a.succ n.succ) else Int.negOfNat (Nat.pow a.succ n.succ))=(if n%2=0 then Int.ofNat (Nat.pow a.succ n) else Int.negOfNat (Nat.pow a.succ n))*Int.negSucc a
    cases parityNext n with
    | inl e=>
      have ne:n.succ%2≠0:=fun h=>Nat.noConfusion (e.2.symm.trans h)
      rw [if_pos e.1,if_neg ne];rfl
    | inr e=>
      have ne:n%2≠0:=fun h=>Nat.noConfusion (e.1.symm.trans h)
      rw [if_neg ne,if_pos e.2,negNatMulNegSuccCF];rfl
def monoidCF : Monoid Int where
  mul:=Int.mul
  mul_assoc:=intMulAssoc
  one:=Int.ofNat 1
  one_mul:=intOneMulCF
  mul_one:=intMulOne
  npow n a:=Int.pow a n
  npow_zero:=fun a=>by cases a <;> rfl
  npow_succ:=intPowSucc
abbrev IU := @Units Int monoidCF
private theorem signSquare (n:Nat) : Int.pow (Int.negSucc 0) n * Int.pow (Int.negSucc 0) n=1 := by
  change (if n%2=0 then Int.ofNat (Nat.pow 1 n) else Int.negOfNat (Nat.pow 1 n)) * (if n%2=0 then Int.ofNat (Nat.pow 1 n) else Int.negOfNat (Nat.pow 1 n))=1
  rw [show Nat.pow 1 n=1 from Nat.one_pow _]
  by_cases h:n%2=0
  · rw [if_pos h];rfl
  · rw [if_neg h];rfl
def signPow (n:Nat) : IU := ⟨Int.pow (Int.negSucc 0) n,Int.pow (Int.negSucc 0) n,signSquare n,signSquare n⟩
def signedPower (z:Int) : IU :=
  match z with
  | .ofNat n=>signPow n
  | .negSucc n=>signPow n.succ
def signedVal (z:Int) : Int := (signedPower z).val
theorem signedValEq (z:Int) : signedVal z=Int.pow (Int.negSucc 0) z.natAbs := by cases z <;> rfl
#print axioms monoidCF
#print axioms signedVal
#print axioms signedValEq
open Lean Elab Command in
run_cmd liftTermElabM do
  let e←getEnv
  let raw←getConstInfo ``Int.negOnePow
  let clean←getConstInfo ``signedPower
  let .ok true:=Kernel.isDefEq e {} raw.type clean.type | throwError "unit type mismatch"
  let .ok true:=Kernel.isDefEq e {} (mkConst ``Int.negOnePow) (mkConst ``signedPower) | throwError "native signed power mismatch"
  IO.println "native signed power exact"

variable {A:Type u} {B:Type v} {f:A→B} {c x:A}
private def Anti [Add A] [Neg B] (f:A→B) (c:A):Prop := ∀ x:A,f (x+c)= -(f x)
section ScalarGroup
variable [g:AddGroup A] [b:SubtractionMonoid B]
local instance (priority:=4000) alphaNeg : Neg A := g.toSubNegMonoid.toNeg
local instance (priority:=4000) alphaSub : Sub A := g.toSubNegMonoid.toSub
local instance (priority:=4000) alphaZsmul : ZSMul A := g.toSubNegMonoid.toZSMul
local instance (priority:=4000) alphaSMul : SMul Int A := ZSMul.toSMul
local instance (priority:=4000) betaNeg : Neg B := b.toSubNegMonoid.toNeg
local instance (priority:=4000) betaZsmul : ZSMul B := b.toSubNegMonoid.toZSMul
local instance (priority:=4000) betaSMul : SMul Int B := ZSMul.toSMul
private theorem zNatScalar (a:A) (n:Nat) : (n:Int)•a=n•a := by
  refine propagate (fun k=>(k:Int)•a=k•a) ?_ ?_ n
  · exact (g.toSubNegMonoid.zsmul_zero' a).trans (zero_nsmul a).symm
  · intro k ih;exact (g.toSubNegMonoid.zsmul_succ' k a).trans ((congrArg (fun t=>t+a) ih).trans (succ_nsmul a k).symm)
private theorem zNegScalar (a:A) (n:Nat) : Int.negSucc n•a=-(n.succ•a) :=
  (g.toSubNegMonoid.zsmul_neg' n a).trans (congrArg Neg.neg (zNatScalar a n.succ))
theorem antiAddZ (h:Anti f c) (n:Int) : f (x+n•c)=signedVal n•f x := by
  rw [signedValEq]
  cases n with
  | ofNat k =>
    change f (x+(k:Int)•c)=(Int.pow (Int.negSucc 0) k)•f x
    rw [zNatScalar]; exact antiAddNat h k
  | negSucc k =>
    rw [zNegScalar]
    change f (x+(-(k.succ•c)))=(Int.pow (Int.negSucc 0) k.succ)•f x
    rw [←g.toSubNegMonoid.sub_eq_add_neg]
    exact antiSubNat h k.succ
theorem antiSubZ (h:Anti f c) (n:Int) : f (x-n•c)=signedVal n•f x := by
  rw [signedValEq]
  cases n with
  | ofNat k =>
    change f (x-(k:Int)•c)=(Int.pow (Int.negSucc 0) k)•f x
    rw [zNatScalar]; exact antiSubNat h k
  | negSucc k =>
    rw [zNegScalar,g.toSubNegMonoid.sub_eq_add_neg]
    have nn: -(-(k.succ•c))=k.succ•c := g.toSubtractionMonoid.toInvolutiveNeg.neg_neg _
    rw [nn]
    exact antiAddNat h k.succ
end ScalarGroup
section ScalarComm
variable [g:AddCommGroup A] [b:SubtractionMonoid B]
local instance (priority:=4000) commalphaNeg : Neg A := g.toAddGroup.toSubNegMonoid.toNeg
local instance (priority:=4000) commalphaSub : Sub A := g.toAddGroup.toSubNegMonoid.toSub
local instance (priority:=4000) commalphaZsmul : ZSMul A := g.toAddGroup.toSubNegMonoid.toZSMul
local instance (priority:=4000) commalphaSMul : SMul Int A := ZSMul.toSMul
local instance (priority:=4000) commbetaNeg : Neg B := b.toSubNegMonoid.toNeg
local instance (priority:=4000) commbetaZsmul : ZSMul B := b.toSubNegMonoid.toZSMul
local instance (priority:=4000) commbetaSMul : SMul Int B := ZSMul.toSMul
theorem antiZSub (h:Anti f c) (n:Int) : f (n•c-x)=signedVal n•f (-x) := by
  rw [g.toAddGroup.toSubNegMonoid.sub_eq_add_neg,add_comm]
  exact antiAddZ h n
end ScalarComm
#print axioms antiAddZ
#print axioms antiSubZ
#print axioms antiZSub

section Cast
variable {R:Type w} [r:AddGroupWithOne R]
local instance castNeg : Neg R := r.toAddGroup.toSubNegMonoid.toNeg
private theorem ofNatCastCF (n:Nat) : ((Int.ofNat n:Int):R) = (n:R) := AddGroupWithOne.intCast_ofNat n
private theorem negSuccCastCF (n:Nat) : ((Int.negSucc n:Int):R) = -(n.succ:R) := AddGroupWithOne.intCast_negSucc n
end Cast
section Ring
variable [ra:NonAssocRing A] [rb:NonAssocRing B]
local instance (priority:=4000) ringAlphaNeg : Neg A := ra.toAddCommGroup.toAddGroup.toSubNegMonoid.toNeg
local instance (priority:=4000) ringAlphaSub : Sub A := ra.toAddCommGroup.toAddGroup.toSubNegMonoid.toSub
local instance (priority:=4000) ringAlphaZsmul : ZSMul A := ra.toAddCommGroup.toAddGroup.toSubNegMonoid.toZSMul
local instance (priority:=4000) ringAlphaSMul : SMul Int A := ZSMul.toSMul
local instance (priority:=4000) ringBetaNeg : Neg B := rb.toAddCommGroup.toAddGroup.toSubNegMonoid.toNeg
local instance (priority:=4000) ringBetaZsmul : ZSMul B := rb.toAddCommGroup.toAddGroup.toSubNegMonoid.toZSMul
local instance (priority:=4000) ringBetaSMul : SMul Int B := ZSMul.toSMul
private theorem scalarMulN {R:Type w} [NonAssocSemiring R] (n:Nat) (a:R) : n•a=(n:R)*a := by
  refine propagate (fun k=>k•a=(k:R)*a) ?_ ?_ n
  · rw [zero_nsmul,Nat.cast_zero,zero_mul]
  · intro k ih;rw [succ_nsmul,ih,Nat.cast_succ,add_mul,one_mul]
private theorem scalarMulZ {R:Type w} [r:NonAssocRing R] (n:Int) (a:R) :
    n•a=(n:R)*a := by
  cases n with
  | ofNat k=>
    change (k:Int)•a=((Int.ofNat k:Int):R)*a
    rw [zNatScalar,ofNatCastCF,scalarMulN]
  | negSucc k=>rw [zNegScalar,negSuccCastCF,neg_mul,scalarMulN]
theorem antiAddIntMul (h:Anti f c) (n:Int) : f (x+(n:A)*c)=(signedVal n:B)*f x := by
  rw [←scalarMulZ,←scalarMulZ];exact antiAddZ h n
theorem antiSubIntMul (h:Anti f c) (n:Int) : f (x-(n:A)*c)=(signedVal n:B)*f x := by
  rw [←scalarMulZ,←scalarMulZ];exact antiSubZ h n
theorem antiIntMulSub (h:Anti f c) (n:Int) : f ((n:A)*c-x)=(signedVal n:B)*f (-x) := by
  rw [←scalarMulZ,←scalarMulZ];exact antiZSub h n
end Ring
#print axioms antiAddIntMul
#print axioms antiSubIntMul
#print axioms antiIntMulSub
end Peanlib.CloudSignedAnti
