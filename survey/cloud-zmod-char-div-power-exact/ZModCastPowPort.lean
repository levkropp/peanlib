import ZModUniversalCast
namespace Peanlib.CloudZModCastPow
open Peanlib.CloudZModUniversalCast Peanlib.CloudNatCastMapPrime Peanlib.CloudIntCastArithmetic Peanlib.Compare
universe u
theorem splitRemainder (m a b r s : Nat) (hr : r<m) (hs : s<m)
    (e : m*a+r=m*b+s) : r=s := by
  apply Decidable.byContradiction
  intro deny
  apply Replay.exportedNegative
  intro _ hsplit
  apply hsplit m a b r s ((nltIff _ _).mpr hr) ((nltIff _ _).mpr hs)
  intro forward _
  exact forward e (fun _ hrs=>deny hrs)
theorem parityNextCF (k : Nat) :
    (k%2=0 ∧ k.succ%2=1) ∨ (k%2=1 ∧ k.succ%2=0) := by
  have L:=Nat.mod_lt k (Nat.succ_pos 1)
  have E:=splitNat (Nat.succ_pos 1) k
  cases F:k%2 with
  | zero =>
    left
    refine ⟨rfl,?_⟩
    rw [F,Nat.add_zero] at E
    have T:2*(k.succ/2)+k.succ%2=2*(k/2)+1:=(splitNat (Nat.succ_pos 1) k.succ).trans (congrArg Nat.succ E.symm)
    exact splitRemainder 2 (k.succ/2) (k/2) (k.succ%2) 1 (Nat.mod_lt _ (Nat.succ_pos 1)) (Nat.succ_lt_succ (Nat.zero_lt_succ 0)) T
  | succ r =>
    cases r with
    | zero =>
      right
      refine ⟨rfl,?_⟩
      rw [F] at E
      have T:2*(k.succ/2)+k.succ%2=2*(k/2).succ+0:=(splitNat (Nat.succ_pos 1) k.succ).trans ((congrArg Nat.succ E.symm).trans (by rw [Nat.mul_succ,Nat.add_zero]))
      exact splitRemainder 2 (k.succ/2) (k/2).succ (k.succ%2) 0 (Nat.mod_lt _ (Nat.succ_pos 1)) (Nat.succ_pos 1) T
    | succ r =>
      rw [F] at L
      exact False.elim (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))) L)
theorem negNatMulNegSuccCF (a b : Nat) : Int.negOfNat a * Int.negSucc b=Int.ofNat (a*b.succ) := by
  cases a with
  | zero =>
    change Int.negOfNat (0*b.succ)=Int.ofNat (0*b.succ)
    rw [Nat.zero_mul];rfl
  | succ a => rfl
theorem intPowZeroCF (a : Int) : Int.pow a 0=Int.ofNat 1 := by cases a <;> rfl
theorem intPowSuccCF (a : Int) (k : Nat) : Int.pow a k.succ=Int.pow a k*a := by
  cases a with
  | ofNat a => rfl
  | negSucc a =>
    change (if k.succ%2=0 then Int.ofNat (Nat.pow a.succ k.succ) else Int.negOfNat (Nat.pow a.succ k.succ))=(if k%2=0 then Int.ofNat (Nat.pow a.succ k) else Int.negOfNat (Nat.pow a.succ k))*Int.negSucc a
    cases parityNextCF k with
    | inl e =>
      have H:k.succ%2≠0:=fun h=>Nat.noConfusion (e.2.symm.trans h)
      rw [if_pos e.1,if_neg H]
      rfl
    | inr e =>
      have H:k%2≠0:=fun h=>Nat.noConfusion (e.1.symm.trans h)
      rw [if_neg H,if_pos e.2,negNatMulNegSuccCF]
      rfl
def zPow (n:Nat) : Nat→ZMod n→ZMod n :=
  Nat.casesOn n (fun k a=>Int.pow a k)
    (fun m=> @npowRec (Fin m.succ) ⟨zOne m.succ⟩ ⟨zMul m.succ⟩)
theorem zpowZeroCF (n:Nat) (a:ZMod n) : zPow n 0 a=zOne n := by
  cases n with
  | zero=>exact intPowZeroCF a
  | succ n=>rfl
theorem zpowSuccCF (n k:Nat) (a:ZMod n) : zPow n k.succ a=zMul n (zPow n k a) a := by
  cases n with
  | zero=>exact intPowSuccCF a k
  | succ n=>rfl
theorem castPowCF {n:Nat} {R:Type u} [Ring R] {m:Nat} [CharP R m]
    (h:m∣n) (a:ZMod n) (k:Nat) : (zcastC n (zPow n k a):R)=(zcastC n a)^k := by
  refine propagate (fun k=> (zcastC n (zPow n k a):R)=(zcastC n a)^k) ?_ ?_ k
  · rw [zpowZeroCF,castOneCF h,pow_zero]
  · intro k e;rw [zpowSuccCF,castMulCF h,e,pow_succ]
theorem castPowEq {n:Nat} {R:Type u} [Ring R] [CharP R n]
    (a:ZMod n) (k:Nat) : (zcastC n (zPow n k a):R)=(zcastC n a)^k :=
  castPowCF (⟨1,(Nat.mul_one n).symm⟩) a k
end Peanlib.CloudZModCastPow
#print axioms Peanlib.CloudZModCastPow.castPowCF
#print axioms Peanlib.CloudZModCastPow.castPowEq
