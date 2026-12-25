import IntervalRatNNRatNormalizeSupport
import IntervalRatNNRatOrderSupport
import IntervalRatGraphSupport
import IntervalRatNNRatIntegerSupport
import Lean.Util.CollectAxioms
set_option linter.deprecated false
set_option linter.auxLemma false
namespace Peanlib.RatSignedNormalizeBridge
open Peanlib.IntervalRatCompare Peanlib.RatCoreBridge Peanlib.RatOrderBridge Peanlib.RatNormalizeBridge
open Peanis.Analysis.IntervalRatDifference

theorem exactSuccDiv (a g : Nat) (hg : 0<g) (h : g ∣ a+1) :
    a/g+1=(a+1)/g := by
  cases g with
  | zero => exact False.elim (Nat.not_lt_zero _ hg)
  | succ k =>
    have e := mulQuot h
    have hp := quotPos k.succ (a+1) h (fun e => Nat.noConfusion e)
    cases eqQ : (a+1)/k.succ with
    | zero =>
      rw [eqQ] at hp
      exact False.elim (Nat.not_lt_zero _ hp)
    | succ t =>
      rw [eqQ] at e
      change ((k+1)*t+k).succ = a.succ at e
      have h1 : (k+1)*t+k=a := Nat.succ.inj e
      have h2 := (splitUnique (Nat.mod_lt a (Nat.succ_pos k)) (Nat.lt_succ_self k) ((splitNat (Nat.succ_pos k) a).trans h1.symm)).1
      exact congrArg Nat.succ h2

def zquot (z : Int) (g : Nat) : Int := Int.ediv z (Int.ofNat g)

theorem zquotAbs (z : Int) (g : Nat) (hp : 0<g) (h : g ∣ z.natAbs) :
    (zquot z g).natAbs = z.natAbs/g := by
  cases z with
  | ofNat n => rfl
  | negSucc n =>
    cases g with
    | zero => exact False.elim (Nat.not_lt_zero _ hp)
    | succ g => exact exactSuccDiv n g.succ hp h

theorem absMul (a b : Int) : (Int.mul a b).natAbs = a.natAbs*b.natAbs := by
  cases a with
  | ofNat a =>
    cases b with
    | ofNat b => rfl
    | negSucc b => exact Int.natAbs_negOfNat (a*b.succ)
  | negSucc a =>
    cases b with
    | ofNat b => exact Int.natAbs_negOfNat (a.succ*b)
    | negSucc b => rfl

theorem zquotRestore (z : Int) (g : Nat) (hp : 0<g) (h : g ∣ z.natAbs) :
    Int.mul (zquot z g) (Int.ofNat g) = z := by
  cases z with
  | ofNat n =>
    exact congrArg Int.ofNat ((Nat.mul_comm _ _).trans (mulQuot h))
  | negSucc n =>
    cases g with
    | zero => exact False.elim (Nat.not_lt_zero _ hp)
    | succ g =>
      have e : (n/g.succ+1)*g.succ=n+1 :=
        (congrArg (· * g.succ) (exactSuccDiv n g.succ hp h)).trans ((Nat.mul_comm _ _).trans (mulQuot h))
      exact congrArg Int.negOfNat e

def normSigned (z : Int) (d : Nat) : Rat :=
  if hd : d=0 then rzero
  else if hg : Nat.gcd z.natAbs d=1 then ⟨z,d,hd,hg⟩
  else
    let g := Nat.gcd z.natAbs d
    ⟨zquot z g,d/g,
      fun e => Nat.not_lt_zero _ (e ▸ quotPos _ _ (gcdGreatest z.natAbs d).2.1 hd),
      Eq.mpr (congrArg (fun t => Nat.Coprime t (d/g))
        (zquotAbs z g (gcdPos z.natAbs d hd) (gcdGreatest z.natAbs d).1))
        (gcdQuotCoprime z.natAbs d hd)⟩

def divSigned (a b : Int) : Rat :=
  Rat.divInt.match_3 (fun _ _ => Rat) a b
    (fun n d => inline (normSigned n d))
    (fun n d => normSigned (Int.neg n) d.succ)

theorem normScale (z : Int) (d : Nat) (hd : d≠0) :
  let g := Nat.gcd z.natAbs d
  0<g ∧ Int.mul (normSigned z d).num (Int.ofNat g)=z ∧ g*(normSigned z d).den=d := by
  dsimp only
  refine ⟨gcdPos z.natAbs d hd, ?_⟩
  unfold normSigned
  rw [dif_neg hd]
  split
  · rename_i hg
    change Int.mul z (Int.ofNat (Nat.gcd z.natAbs d))=z ∧ Nat.gcd z.natAbs d*d=d
    rw [hg]
    exact ⟨by cases z with
      | ofNat n => exact congrArg Int.ofNat (Nat.mul_one n)
      | negSucc n => exact congrArg Int.negOfNat (Nat.mul_one n.succ),Nat.one_mul _⟩
  · exact ⟨zquotRestore z _ (gcdPos z.natAbs d hd) (gcdGreatest z.natAbs d).1,mulQuot (gcdGreatest z.natAbs d).2.1⟩

theorem normAbsScale (z : Int) (d : Nat) (hd : d≠0) :
  let g := Nat.gcd z.natAbs d
  0<g ∧ g*(normSigned z d).num.natAbs=z.natAbs ∧ g*(normSigned z d).den=d := by
  have h := normScale z d hd
  refine ⟨h.1,?_,h.2.2⟩
  exact (Nat.mul_comm _ _).trans ((absMul _ _).symm.trans (congrArg Int.natAbs h.2.1))

theorem normZeroDen (z : Int) : normSigned z 0=rzero := by
  unfold normSigned
  rw [dif_pos rfl]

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

theorem intZeroMul (a : Int) : Int.mul 0 a = 0 :=
  (intMulComm _ _).trans (Int.mul_zero a)

abbrev idvd (a b : Int) : Prop := ∃ c : Int, b=Int.mul a c

theorem absDvdToInt {a b : Int} (h : dvdR a.natAbs b.natAbs) : idvd a b := by
  obtain ⟨q,e⟩ := h
  cases a with
  | ofNat a =>
    cases b with
    | ofNat b => exact ⟨Int.ofNat q,(congrArg Int.ofNat e).symm⟩
    | negSucc b =>
      exact ⟨Int.neg (Int.ofNat q),((intMulNeg (Int.ofNat a) (Int.ofNat q)).trans (congrArg Int.negOfNat e)).symm⟩
  | negSucc a =>
    cases b with
    | ofNat b =>
      exact ⟨Int.neg (Int.ofNat q),((intMulNeg (Int.negSucc a) (Int.ofNat q)).trans ((negNegOfNat _).trans (congrArg Int.ofNat e))).symm⟩
    | negSucc b =>
      exact ⟨Int.ofNat q,(congrArg Int.negOfNat e).symm⟩

theorem divAbsScale (a b : Int) (hb : b≠0) :
    let g := Nat.gcd a.natAbs b.natAbs
    0<g ∧ g*(divSigned a b).num.natAbs=a.natAbs ∧ g*(divSigned a b).den=b.natAbs := by
  cases b with
  | ofNat d =>
    exact normAbsScale a d (fun e => hb (congrArg Int.ofNat e))
  | negSucc d =>
    have h := normAbsScale (Int.neg a) d.succ (fun e => Nat.noConfusion e)
    dsimp only at h ⊢
    rw [absNeg] at h
    exact h

theorem divScale (a b : Int) (hb : b≠0) :
  ∃ c : Int, a=Int.mul c (divSigned a b).num ∧ b=Int.mul c (Int.ofNat (divSigned a b).den) := by
  cases b with
  | ofNat d =>
    let g := Nat.gcd a.natAbs d
    have h := normScale a d (fun e => hb (congrArg Int.ofNat e))
    exact ⟨Int.ofNat g,(h.2.1.symm.trans (intMulComm _ _)),(congrArg Int.ofNat h.2.2).symm⟩
  | negSucc d =>
    let g := Nat.gcd (Int.neg a).natAbs d.succ
    have h := normScale (Int.neg a) d.succ (fun e => Nat.noConfusion e)
    refine ⟨Int.neg (Int.ofNat g),?_,?_⟩
    · have e := (intNegMul (Int.ofNat g) (normSigned (Int.neg a) d.succ).num).trans
        ((congrArg Int.neg ((intMulComm _ _).trans h.2.1)).trans (Int.neg_neg a))
      exact e.symm
    · have e := (intNegMul (Int.ofNat g) (Int.ofNat (normSigned (Int.neg a) d.succ).den)).trans
        (congrArg Int.neg (congrArg Int.ofNat h.2.2))
      exact e.symm

theorem divZero (a : Int) : divSigned a 0=rzero := normZeroDen a

theorem normSignedCoprime (z : Int) (d : Nat) (hd : d≠0) (h : Nat.gcd z.natAbs d=1) :
  normSigned z d=Rat.mk' z d hd h := by
  unfold normSigned
  rw [dif_neg hd,dif_pos h]

theorem scaleCoords (z : Int) (g : Nat) (hg : 0<g) :
    ipos (Int.mul z (Int.ofNat g))=ipos z*g ∧ ineg (Int.mul z (Int.ofNat g))=ineg z*g := by
  cases z with
  | ofNat n => exact ⟨rfl,(Nat.zero_mul g).symm⟩
  | negSucc n =>
    have hp := Nat.mul_pos (Nat.succ_pos n) hg
    change ipos (Int.negOfNat ((n+1)*g))=0*g ∧ ineg (Int.negOfNat ((n+1)*g))=(n+1)*g
    cases e : (n+1)*g with
    | zero =>
      rw [e] at hp
      exact False.elim (Nat.not_lt_zero _ hp)
    | succ k =>
      exact ⟨(Nat.zero_mul g).symm,rfl⟩

theorem normSignedCoords (z : Int) (d : Nat) (hd : d≠0) :
  let g := Nat.gcd z.natAbs d
  0<g ∧ g*ipos (normSigned z d).num=ipos z ∧ g*ineg (normSigned z d).num=ineg z := by
  have h := normScale z d hd
  have v := scaleCoords (normSigned z d).num (Nat.gcd z.natAbs d) h.1
  refine ⟨h.1,?_,?_⟩
  · exact (Nat.mul_comm _ _).trans (v.1.symm.trans (congrArg ipos h.2.1))
  · exact (Nat.mul_comm _ _).trans (v.2.symm.trans (congrArg ineg h.2.1))

theorem crossZeroLeft (a : Rat) : crossLeft a rzero=ipos a.num := by
  unfold crossLeft
  change ipos a.num*1+0*a.den=ipos a.num
  rw [Nat.mul_one,Nat.zero_mul,Nat.add_zero]
theorem crossZeroRight (a : Rat) : crossRight a rzero=ineg a.num := by
  unfold crossRight
  change ineg a.num*1+0*a.den=ineg a.num
  rw [Nat.mul_one,Nat.zero_mul,Nat.add_zero]
theorem crossZeroRevLeft (a : Rat) : crossLeft rzero a=ineg a.num :=
  (revCross a rzero).trans (crossZeroRight a)
theorem crossZeroRevRight (a : Rat) : crossRight rzero a=ipos a.num :=
  (revCross rzero a).symm.trans (crossZeroLeft a)

theorem ratNegSign (q : Rat) : rlt q rzero ↔ ipos q.num<ineg q.num := by
  have h := ratLtCross q rzero
  rw [crossZeroLeft,crossZeroRight] at h
  exact h
theorem ratPosSign (q : Rat) : rlt rzero q ↔ ineg q.num<ipos q.num := by
  have h := ratLtCross rzero q
  rw [crossZeroRevLeft,crossZeroRevRight] at h
  exact h
theorem ratNonposSign (q : Rat) : rle q rzero ↔ ipos q.num≤ineg q.num := by
  have h := ratLeCross q rzero
  rw [crossZeroLeft,crossZeroRight] at h
  exact h
theorem ratNonnegSign (q : Rat) : rle rzero q ↔ ineg q.num≤ipos q.num := by
  have h := ratLeCross rzero q
  rw [crossZeroRevLeft,crossZeroRevRight] at h
  exact h

theorem intNegSign (z : Int) : z<0 ↔ ipos z<ineg z := by
  have h := signedLt z 0
  change (z<0 ↔ ipos z+0<ineg z+0) at h
  rw [Nat.add_zero,Nat.add_zero] at h
  exact h
theorem intPosSign (z : Int) : 0<z ↔ ineg z<ipos z := by
  have h := signedLt 0 z
  change (0<z ↔ 0+ineg z<0+ipos z) at h
  rw [Nat.zero_add,Nat.zero_add] at h
  exact h
theorem intNonposSign (z : Int) : z≤0 ↔ ipos z≤ineg z := by
  have h := signedLe z 0
  change (z≤0 ↔ ipos z+0≤ineg z+0) at h
  rw [Nat.add_zero,Nat.add_zero] at h
  exact h
theorem intNonnegSign (z : Int) : 0≤z ↔ ineg z≤ipos z := by
  have h := signedLe 0 z
  change (0≤z ↔ 0+ineg z≤0+ipos z) at h
  rw [Nat.zero_add,Nat.zero_add] at h
  exact h

abbrev gcdR (a b g : Nat) : Prop :=
    dvdR g a ∧ dvdR g b ∧ ∀ f : Nat,dvdR f a→dvdR f b→dvdR f g

theorem gcdGraph (a b : Nat) : gcdR a b (Nat.gcd a b) := by
  have h := gcdGreatest a b
  exact ⟨(dvdIff _ _).mpr h.1,(dvdIff _ _).mpr h.2.1,fun d a b =>
    (dvdIff _ _).mpr (h.2.2 d ((dvdIff _ _).mp a) ((dvdIff _ _).mp b))⟩

end Peanlib.RatSignedNormalizeBridge
#print axioms Peanlib.RatSignedNormalizeBridge.normSigned
#print axioms Peanlib.RatSignedNormalizeBridge.divSigned


