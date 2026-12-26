import NormOperations
import NAExactTri
namespace Peanlib.PadicNormAdd
open Peanlib.Compare Peanlib.RatValuation Peanlib.PadicNormExact Peanlib.PadicNormProduct
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
abbrev Pos (a:Rat) := a.num=Int.ofNat a.num.natAbs

theorem posLe {a b:Rat} (ha:Pos a) (hb:Pos b) : rle a b ↔ a.num.natAbs*b.den≤b.num.natAbs*a.den := by
  have e:=Peanlib.RatOrderBridge.ratLeCross a b
  unfold Peanlib.RatOrderBridge.crossLeft Peanlib.RatOrderBridge.crossRight at e
  rw [ha,hb] at e
  change rle a b ↔ a.num.natAbs*b.den+0*a.den≤0*b.den+b.num.natAbs*a.den at e
  rw [Nat.zero_mul,Nat.zero_mul,Nat.add_zero,Nat.zero_add] at e
  exact e

theorem mulLeCF (k:Nat) {a b:Nat} (h:a≤b) : k*a≤k*b := by
  obtain ⟨d,e⟩:=Nat.le.dest h
  rw [←e,Nat.mul_add]
  exact Nat.le_add_right _ _

theorem mulLtCF {k a b:Nat} (hk:0<k) (h:a<b) : k*a<k*b := by
  have e:=mulLeCF k h
  rw [Nat.mul_succ] at e
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) e

theorem mulLeCancelCF {k a b:Nat} (hk:0<k) (h:k*a≤k*b) : a≤b := by
  cases Nat.le_total a b with
  | inl h=>exact h
  | inr h'=>
    cases Nat.eq_or_lt_of_le h' with
    | inl e=>exact e ▸ Nat.le_refl _
    | inr t=>exact False.elim (Nat.not_lt_of_ge h (mulLtCF hk t))

theorem zpowPos (p:Nat) (hp:0<p) (x:Int) : Pos (rzpow (rnat p) x) := by
  rw [←decomp x]
  exact (ratioDiff p hp _ _).1

theorem zpowMono (p:Nat) (hp:0<p) (x y:Int) (h:x≤y) : rle (rzpow (rnat p) x) (rzpow (rnat p) y) := by
  obtain ⟨huPos,hu⟩:=ratioDiff p hp (ip x) (ineg x)
  obtain ⟨hvPos,hv⟩:=ratioDiff p hp (ip y) (ineg y)
  rw [decomp x] at huPos hu
  rw [decomp y] at hvPos hv
  let u:=rzpow (rnat p) x
  let v:=rzpow (rnat p) y
  have hs : ip x+ineg y≤ineg x+ip y := (Peanlib.RatOrderBridge.signedLe x y).mp h
  apply (posLe huPos hvPos).mpr
  apply mulLeCancelCF (powPosPA hp (ineg x+ineg y))
  calc
    rp p (ineg x+ineg y)*(u.num.natAbs*v.den) = (u.num.natAbs*rp p (ineg x))*(v.den*rp p (ineg y)) := by
      rw [show rp p (ineg x+ineg y)=rp p (ineg x)*rp p (ineg y) from powerAdd p _ _]
      exact (Nat.mul_comm _ _).trans (shuffleMul _ _ _ _)
    _ = (u.den*rp p (ip x))*(v.den*rp p (ineg y)) := congrArg (·*(v.den*rp p (ineg y))) hu
    _ = (u.den*v.den)*rp p (ip x+ineg y) := (shuffleMul _ _ _ _).trans (congrArg ((u.den*v.den)*·) (powerAdd p _ _).symm)
    _ ≤ (u.den*v.den)*rp p (ineg x+ip y) := mulLeCF _ (powMonoPA hp hs)
    _ = (u.den*rp p (ineg x))*(v.den*rp p (ip y)) := (congrArg ((u.den*v.den)*·) (powerAdd p _ _)).trans (shuffleMul _ _ _ _)
    _ = (u.den*rp p (ineg x))*(v.num.natAbs*rp p (ineg y)) := congrArg ((u.den*rp p (ineg x))*·) hv.symm
    _ = rp p (ineg x+ineg y)*(v.num.natAbs*u.den) := by
      rw [show rp p (ineg x+ineg y)=rp p (ineg x)*rp p (ineg y) from powerAdd p _ _]
      exact (shuffleMul _ _ _ _).trans ((congrArg (·*(rp p (ineg x)*rp p (ineg y))) (Nat.mul_comm _ _)).trans (Nat.mul_comm _ _))

theorem negLeCF {a b:Int} (h:a≤b) : Int.neg b≤Int.neg a := by
  have e:diff (ineg b) (ip b)=Int.neg b := (negSubSwap _ _).symm.trans (congrArg Int.neg (decomp b))
  have f:diff (ineg a) (ip a)=Int.neg a := (negSubSwap _ _).symm.trans (congrArg Int.neg (decomp a))
  have h1 : Peanis.Analysis.Difference.value (ineg b) (ip b)=Int.neg b := (Peanis.Analysis.Difference.as_sub _ _).trans e
  have h2 : Peanis.Analysis.Difference.value (ineg a) (ip a)=Int.neg a := (Peanis.Analysis.Difference.as_sub _ _).trans f
  have hh : ip a+ineg b≤ineg a+ip b := (Peanlib.RatOrderBridge.signedLe a b).mp h
  have ht : ineg b+ip a≤ip b+ineg a := by rw [Nat.add_comm (ineg b) (ip a),Nat.add_comm (ip b) (ineg a)];exact hh
  exact Eq.mp (congrArg (fun v:Int=>Int.neg b≤v) h2) (Eq.mp (congrArg (fun u:Int=>u≤Peanis.Analysis.Difference.value (ineg a) (ip a)) h1) ((Peanis.Analysis.Difference.le _ _ _ _).mpr ht))
#print axioms posLe
#print axioms mulLeCF
#print axioms mulLtCF
#print axioms mulLeCancelCF
#print axioms zpowPos
#print axioms zpowMono
#print axioms negLeCF
end Peanlib.PadicNormAdd



