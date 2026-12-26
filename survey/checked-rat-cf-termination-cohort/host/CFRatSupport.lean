import Mathlib.Algebra.ContinuedFractions.Computation.TerminatesIffRat
import NNRatExactNormalized_4c091710f721
import CFGraphSupport
namespace Peanlib.CFRatSupport
open GenContFract
open Peanlib.RatCoreBridge Peanlib.RatOrderBridge Peanlib.RatDivisionBridge Peanlib.RatSignedNormalizeBridge
open Peanlib.NNRatCeilSupport Peanlib.RatFloorSupport Peanlib.RatFractSupport Peanlib.RatAdditionBridge Peanlib.SignedCongr Peanlib.SignedDiv
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
abbrev ac : AddCert := RatCFPriorReplay.arithmetic.1
abbrev fc : FloorCert := RatCFPriorReplay.arithmetic.2.1.2.1
def pairOf (q : Rat) : IntFractPair Rat := ⟨Rat.floor q,rfract ac q⟩
def cfStream (q : Rat) : Nat → Option (IntFractPair Rat)
  | 0 => some (pairOf q)
  | n+1 => (cfStream q n).bind fun p =>
    if p.fr = rzero then none else some (pairOf (rinv p.fr))
def coords : Option (IntFractPair Rat) → Nat × Nat
  | none => (0,0)
  | some p => (p.fr.num.natAbs,p.fr.den)

theorem addNegCancelCF (a b : Int) : Int.add (Int.add a b) (Int.neg b)=a := by
  let u := ipos a
  let v := ineg a
  let p := ipos b
  let q := ineg b
  have ea : RatCFPriorPeanis.Analysis.Difference.value u v=a := decode a
  have eb : RatCFPriorPeanis.Analysis.Difference.value p q=b := decode b
  have en : RatCFPriorPeanis.Analysis.Difference.value q p=Int.neg b :=
    (RatCFPriorPeanis.Analysis.Difference.flip p q).trans (congrArg Int.neg eb)
  have eab : RatCFPriorPeanis.Analysis.Difference.value (u+p) (v+q)=Int.add a b :=
    (RatCFPriorPeanis.Analysis.Difference.add u v p q).trans (congrArg₂ Int.add ea eb)
  calc
    Int.add (Int.add a b) (Int.neg b) =
      Int.add (RatCFPriorPeanis.Analysis.Difference.value (u+p) (v+q)) (RatCFPriorPeanis.Analysis.Difference.value q p) :=
      (congrArg₂ Int.add eab en).symm
    _ = RatCFPriorPeanis.Analysis.Difference.value ((u+p)+q) ((v+q)+p) :=
      (RatCFPriorPeanis.Analysis.Difference.add (u+p) (v+q) q p).symm
    _ = RatCFPriorPeanis.Analysis.Difference.value (u+(p+q)) (v+(p+q)) :=
      congrArg₂ RatCFPriorPeanis.Analysis.Difference.value (Nat.add_assoc u p q)
        ((Nat.add_assoc v q p).trans (congrArg (Nat.add v) (Nat.add_comm q p)))
    _ = RatCFPriorPeanis.Analysis.Difference.value u v :=
      RatCFPriorPeanis.Analysis.Difference.cancel_right u v (p+q)
    _ = a := ea

theorem fracNumRem (q : Rat) : (pairOf q).fr.num = q.num % Int.ofNat q.den := by
  let d := Int.ofNat q.den
  let k := Int.ediv q.num d
  let t := Int.mul d k
  have h := fractNum ac q
  change (pairOf q).fr.num = Int.add q.num (Int.neg (Int.mul (Rat.floor q) d)) at h
  have eqt : Int.mul (Rat.floor q) d=t :=
    (congrArg (fun z => Int.mul z d) (floorDef fc q)).trans (intMulComm k d)
  have st : q.num = Int.add (q.num%d) t := edivDecompose q.num d
  calc
    (pairOf q).fr.num = Int.add q.num (Int.neg (Int.mul (Rat.floor q) d)) := h
    _ = Int.add q.num (Int.neg t) := congrArg (fun z => Int.add q.num (Int.neg z)) eqt
    _ = Int.add (Int.add (q.num%d) t) (Int.neg t) := congrArg (fun z => Int.add z (Int.neg t)) st
    _ = q.num % d := addNegCancelCF _ _
theorem fracNumNat (q : Rat) : ∃ a : Nat, (pairOf q).fr.num = Int.ofNat a := by
  obtain ⟨a,ha,_,_⟩ := remRep q.num (Int.ofNat q.den) (denPos q)
  exact ⟨a,(fracNumRem q).trans ha⟩
theorem pairDen (q : Rat) : (pairOf q).fr.den = q.den := fractDen ac q
theorem someNum (q : Rat) (n : Nat) (p : IntFractPair Rat) (h : cfStream q n = some p) : ∃ a : Nat, p.fr.num = Int.ofNat a := by
  cases n with
  | zero =>
    change some (pairOf q)=some p at h
    cases Option.some.inj h
    exact fracNumNat q
  | succ n =>
    change ((cfStream q n).bind fun p => if p.fr=rzero then none else some (pairOf (rinv p.fr)))=some p at h
    cases e : cfStream q n with
    | none => rw [e] at h; cases h
    | some v =>
      rw [e] at h
      change (if v.fr=rzero then none else some (pairOf (rinv v.fr)))=some p at h
      split at h
      · cases h
      · cases Option.some.inj h
        exact fracNumNat (rinv v.fr)
theorem numPos (p : IntFractPair Rat) (hn : ∃ a : Nat,p.fr.num=Int.ofNat a) (h : p.fr≠rzero) :
    0<p.fr.num := by
  obtain ⟨a,e⟩ := hn
  have ap : 0<a := Nat.pos_of_ne_zero (fun ha => h (ratZeroByNum (e.trans (congrArg Int.ofNat ha))))
  rw [e]
  exact intNatLt.mpr ap
theorem projectStep (q : Rat) (n : Nat) :
    coords (cfStream q n.succ) = CFGraphSupport.next (coords (cfStream q n)) := by
  change coords ((cfStream q n).bind fun p => if p.fr=rzero then none else some (pairOf (rinv p.fr))) =
    CFGraphSupport.next (coords (cfStream q n))
  cases e : cfStream q n with
  | none => rfl
  | some p =>
    change coords (if p.fr=rzero then none else some (pairOf (rinv p.fr))) =
      CFGraphSupport.next (p.fr.num.natAbs,p.fr.den)
    by_cases h : p.fr=rzero
    · rw [if_pos h,h]
      rfl
    · rw [if_neg h]
      have hp := numPos p (someNum q n p e) h
      have ha : p.fr.num.natAbs≠0 := fun z => posNumNeZero hp (natAbsZero z)
      have hd := p.fr.den_nz
      change ((pairOf (rinv p.fr)).fr.num.natAbs,(pairOf (rinv p.fr)).fr.den) =
        (if p.fr.num.natAbs=0 then (0,0) else if p.fr.den=0 then (0,0) else (p.fr.den%p.fr.num.natAbs,p.fr.num.natAbs))
      rw [if_neg ha,if_neg hd]
      have iv := invPos p.fr hp
      apply Prod.ext
      · change (pairOf (rinv p.fr)).fr.num.natAbs = p.fr.den % p.fr.num.natAbs
        have rem := fracNumRem (rinv p.fr)
        rw [iv.1,iv.2] at rem
        exact congrArg Int.natAbs rem
      · exact (pairDen (rinv p.fr)).trans iv.2
theorem project (q : Rat) (n : Nat) :
    coords (cfStream q n) =
      CFGraphSupport.state (pairOf q).fr.num.natAbs (pairOf q).fr.den n := by
  induction n with
  | zero => rfl
  | succ n ih => exact (projectStep q n).trans (congrArg CFGraphSupport.next ih)
theorem coordSome (q : Rat) (n : Nat) (p : IntFractPair Rat) (h : cfStream q n=some p) :
    CFGraphSupport.state (pairOf q).fr.num.natAbs (pairOf q).fr.den n =
      (p.fr.num.natAbs,p.fr.den) := by
  exact (project q n).symm.trans (congrArg coords h)
theorem intNumAbs (q : Rat) (n : Nat) (p : IntFractPair Rat) (h : cfStream q n=some p) :
    p.fr.num=Int.ofNat p.fr.num.natAbs := by
  obtain ⟨a,e⟩ := someNum q n p h
  rw [e]
  rfl
theorem initNumAbs (q : Rat) : (pairOf q).fr.num=Int.ofNat (pairOf q).fr.num.natAbs := by
  exact intNumAbs q 0 (pairOf q) rfl
theorem streamDecrease (q : Rat) (n : Nat) (p p' : IntFractPair Rat)
    (hp : cfStream q n=some p) (hp' : cfStream q n.succ=some p') : Int.lt p'.fr.num p.fr.num := by
  have e := coordSome q n p hp
  have f := coordSome q n.succ p' hp'
  have hden : 0 < (CFGraphSupport.state (pairOf q).fr.num.natAbs (pairOf q).fr.den n.succ).2 :=
    (congrArg Prod.snd f).symm ▸ denPos p'.fr
  have h := CFGraphSupport.decrease CFGraphSupport.checked (pairOf q).fr.num.natAbs (pairOf q).fr.den n hden
  have h' : p'.fr.num.natAbs < p.fr.num.natAbs := by rw [f,e] at h;exact h
  rw [intNumAbs q n p hp,intNumAbs q n.succ p' hp']
  exact intNatLt.mpr h'
theorem streamBound (q : Rat) (n : Nat) (p : IntFractPair Rat) (hp : cfStream q n=some p) :
    Int.le p.fr.num (Int.sub (pairOf q).fr.num (Int.ofNat n)) := by
  have e := coordSome q n p hp
  have hden : 0 < (CFGraphSupport.state (pairOf q).fr.num.natAbs (pairOf q).fr.den n).2 :=
    (congrArg Prod.snd e).symm ▸ denPos p.fr
  have h := CFGraphSupport.bound CFGraphSupport.checked (pairOf q).fr.num.natAbs (pairOf q).fr.den n hden
  have h' : p.fr.num.natAbs+n ≤ (pairOf q).fr.num.natAbs := by rw [e] at h;exact h
  let x := p.fr.num.natAbs
  let a := (pairOf q).fr.num.natAbs
  have hv : RatCFPriorPeanis.Analysis.Difference.value x 0 ≤ RatCFPriorPeanis.Analysis.Difference.value a n :=
    (RatCFPriorPeanis.Analysis.Difference.le x 0 a n).mpr (by rw [Nat.zero_add]; exact h')
  have hc : Int.le (Int.ofNat x) (Int.sub (Int.ofNat a) (Int.ofNat n)) :=
    Eq.mp (congrArg₂ Int.le (RatCFPriorPeanis.Analysis.Difference.pos x)
      (RatCFPriorPeanis.Analysis.Difference.as_sub a n)) hv
  rw [intNumAbs q n p hp,initNumAbs q]
  exact hc
theorem streamNone (q : Rat) : cfStream q ((pairOf q).fr.num.natAbs.succ) = none := by
  have h := CFGraphSupport.terminates CFGraphSupport.checked (pairOf q).fr.num.natAbs (pairOf q).fr.den
  let n := (pairOf q).fr.num.natAbs.succ
  cases e : cfStream q n with
  | none => rfl
  | some p =>
    have hs := coordSome q n p e
    have h0 : p.fr.den=0 := (congrArg Prod.snd hs).symm.trans h
    exact False.elim (p.fr.den_nz h0)
theorem streamNextNone (q : Rat) (n : Nat) (h : cfStream q n=none) : cfStream q n.succ=none := by
  change ((cfStream q n).bind fun p => if p.fr=rzero then none else some (pairOf (rinv p.fr)))=none
  rw [h]
  rfl
end Peanlib.CFRatSupport
#print axioms Peanlib.CFRatSupport.pairOf
#print axioms Peanlib.CFRatSupport.cfStream
#print axioms Peanlib.CFRatSupport.fracNumRem
#print axioms Peanlib.CFRatSupport.project
#print axioms Peanlib.CFRatSupport.streamDecrease
#print axioms Peanlib.CFRatSupport.streamBound
#print axioms Peanlib.CFRatSupport.streamNone
