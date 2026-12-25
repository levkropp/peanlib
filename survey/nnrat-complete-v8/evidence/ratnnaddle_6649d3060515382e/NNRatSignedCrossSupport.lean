import NNRatProductSupport
namespace Peanlib.NNRatSignedCrossSupport
open Peanlib.RatCoreBridge Peanlib.RatOrderBridge Peanlib.RatSignedNormalizeBridge Peanlib.RatProductBridge

theorem addMul (a b c : Nat) : (a+b)*c=a*c+b*c :=
  (Nat.mul_comm (a+b) c).trans ((Nat.mul_add c a b).trans (congrArg₂ Nat.add (Nat.mul_comm c a) (Nat.mul_comm c b)))

abbrev LeCert := ∀ l r L R g : Nat, 0<g → l*g=L → r*g=R → (l≤r ↔ L≤R)

theorem normCrossLe (cert : LeCert) (a c : Int) (b d : Nat) (hb : 0<b) (hd : 0<d) :
    rle (normSigned a b) (normSigned c d) ↔ Int.mul a (Int.ofNat d) ≤ Int.mul c (Int.ofNat b) := by
  let x := normSigned a b
  let y := normSigned c d
  let g := Nat.gcd a.natAbs b
  let h := Nat.gcd c.natAbs d
  have b0 : b≠0 := fun e => Nat.not_lt_zero 0 (Eq.mp (congrArg (fun n : Nat => 0<n) e) hb)
  have d0 : d≠0 := fun e => Nat.not_lt_zero 0 (Eq.mp (congrArg (fun n : Nat => 0<n) e) hd)
  have gx := normSignedCoords a b b0
  have gy := normSignedCoords c d d0
  have gd := (normScale a b b0).2.2
  have hd' := (normScale c d d0).2.2
  have gp : 0<g*h := Nat.mul_pos gx.1 gy.1
  have left : crossLeft x y*(g*h) = ipos a*d+ineg c*b := by
    change ((ipos x.num*y.den)+(ineg y.num*x.den))*(g*h)=ipos a*d+ineg c*b
    calc
      _ = (ipos x.num*y.den)*(g*h)+(ineg y.num*x.den)*(g*h) := addMul _ _ _
      _ = (ipos x.num*g)*(y.den*h)+(ineg y.num*h)*(x.den*g) := by
        exact congrArg₂ Nat.add (natMulInterchange _ _ _ _) ((congrArg (fun k : Nat => (ineg y.num*x.den)*k) (Nat.mul_comm g h)).trans (natMulInterchange _ _ _ _))
      _ = (g*ipos x.num)*(h*y.den)+(h*ineg y.num)*(g*x.den) := by
        rw [Nat.mul_comm (ipos x.num) g, Nat.mul_comm y.den h, Nat.mul_comm (ineg y.num) h, Nat.mul_comm x.den g]
      _ = ipos a*d+ineg c*b := by rw [gx.2.1,gy.2.2,gd,hd']
  have right : crossRight x y*(g*h) = ineg a*d+ipos c*b := by
    change ((ineg x.num*y.den)+(ipos y.num*x.den))*(g*h)=ineg a*d+ipos c*b
    calc
      _ = (ineg x.num*y.den)*(g*h)+(ipos y.num*x.den)*(g*h) := addMul _ _ _
      _ = (ineg x.num*g)*(y.den*h)+(ipos y.num*h)*(x.den*g) := by
        exact congrArg₂ Nat.add (natMulInterchange _ _ _ _) ((congrArg (fun k : Nat => (ipos y.num*x.den)*k) (Nat.mul_comm g h)).trans (natMulInterchange _ _ _ _))
      _ = (g*ineg x.num)*(h*y.den)+(h*ipos y.num)*(g*x.den) := by
        rw [Nat.mul_comm (ineg x.num) g, Nat.mul_comm y.den h, Nat.mul_comm (ipos y.num) h, Nat.mul_comm x.den g]
      _ = ineg a*d+ipos c*b := by rw [gx.2.2,gy.2.1,gd,hd']
  have raw := cert (crossLeft x y) (crossRight x y) (ipos a*d+ineg c*b) (ineg a*d+ipos c*b) (g*h) gp left right
  have sa := scaleCoords a d hd
  have sc := scaleCoords c b hb
  have cross := signedLe (Int.mul a (Int.ofNat d)) (Int.mul c (Int.ofNat b))
  rw [sa.1,sa.2,sc.1,sc.2] at cross
  exact (ratLeCross x y).trans (raw.trans cross.symm)

theorem intPosNat (n : Nat) (h : 0<Int.ofNat n) : 0<n := by
  have hp := (signedLt 0 (Int.ofNat n)).mp h
  change 0+0 < 0+n at hp
  rw [Nat.zero_add,Nat.zero_add] at hp
  exact hp

theorem intLtIffNotLe (a b : Int) : Int.lt a b ↔ ¬ Int.le b a := by
  constructor
  · intro h e
    have hl := (signedLt a b).mp h
    have he := (signedLe b a).mp e
    rw [Nat.add_comm (ipos b) (ineg a),Nat.add_comm (ineg b) (ipos a)] at he
    exact Nat.not_lt_of_ge he hl
  · intro h
    apply (signedLt a b).mpr
    apply Nat.lt_of_not_ge
    intro e
    apply h
    apply (signedLe b a).mpr
    rw [Nat.add_comm (ipos b) (ineg a),Nat.add_comm (ineg b) (ipos a)]
    exact e

theorem ratLtIffNotLe (a b : Rat) : rlt a b ↔ ¬ rle b a := by
  constructor
  · intro h e
    have hl := (ratLtCross a b).mp h
    have he := (ratLeCross b a).mp e
    rw [revCross a b, ← revCross b a] at he
    exact Nat.not_lt_of_ge he hl
  · intro h
    apply (ratLtCross a b).mpr
    apply Nat.lt_of_not_ge
    intro e
    apply h
    apply (ratLeCross b a).mpr
    rw [revCross a b, ← revCross b a]
    exact e

theorem normCrossLt (cert : LeCert) (a c : Int) (b d : Nat) (hb : 0<b) (hd : 0<d) :
    rlt (normSigned a b) (normSigned c d) ↔ Int.lt (Int.mul a (Int.ofNat d)) (Int.mul c (Int.ofNat b)) := by
  have h := normCrossLe cert c a d b hd hb
  exact (ratLtIffNotLe _ _).trans ((Iff.intro (fun s e => s (h.mpr e)) (fun s e => s (h.mp e))).trans (intLtIffNotLe _ _).symm)
end Peanlib.NNRatSignedCrossSupport
#print axioms Peanlib.NNRatSignedCrossSupport.normCrossLe
#print axioms Peanlib.NNRatSignedCrossSupport.intPosNat
#print axioms Peanlib.NNRatSignedCrossSupport.normCrossLt
