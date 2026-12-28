-- Source only; unverified.
import GroupPowerPort
import SignedPowerPort
import Mathlib.Algebra.Ring.Parity
namespace Peanlib.CloudParityTransport
open Peanlib.CloudGroupPower Peanlib.CloudSignedPower Peanlib.CloudIntCastArithmetic Peanlib.Compare
universe u
set_option maxHeartbeats 0
abbrev OddN (n:Nat) : Prop := ∃ k:Nat,n=2*k+1
theorem natParity (n:Nat) : Even n ∨ OddN n := by
  have h := parityNextCF n
  have e := splitNat (Nat.succ_pos 1) n
  cases h with
  | inl h =>
    left; refine ⟨n/2,?_⟩
    rw [h.1,Nat.add_zero,double] at e; exact e.symm
  | inr h =>
    right; refine ⟨n/2,?_⟩
    rw [h.1] at e; exact e.symm
theorem incompatible {n:Nat} (he : Even n) (ho : OddN n) : False := by
  obtain ⟨a,ha⟩ := he
  obtain ⟨b,hb⟩ := ho
  have eq : 2*a+0=2*b+1 := by rw [Nat.add_zero,double,←ha];exact hb
  have impossible := splitRemainder 2 a b 0 1 (Nat.succ_pos 1) (Nat.succ_lt_succ (Nat.zero_lt_succ 0)) eq
  exact nomatch impossible
section NegPower
variable {R : Type u} [Monoid R] [HasDistribNeg R]
theorem evenNegPow {n:Nat} (h:Even n) (a:R) : (-a)^n=a^n := by
  obtain ⟨k,rfl⟩ := h
  rw [←double,mulPower,mulPower]
  have e : (-a)^2=a^2 := by
    rw [pow_succ,pow_succ,pow_zero,one_mul,pow_succ,pow_succ,pow_zero,one_mul,HasDistribNeg.neg_mul,HasDistribNeg.mul_neg,InvolutiveNeg.neg_neg]
  rw [e]
theorem evenNegOne {n:Nat} (h:Even n) : (-1:R)^n=1 :=
  (evenNegPow h 1).trans (onePower n)
theorem oddNegPow {n:Nat} (h:OddN n) (a:R) : (-a)^n=-(a^n) := by
  obtain ⟨k,rfl⟩ := h
  have he : Even (2*k) := ⟨k,double k⟩
  rw [pow_succ,pow_succ,evenNegPow he,mul_neg]
theorem oddNegOne {n:Nat} (h:OddN n) : (-1:R)^n= -1 := by rw [oddNegPow h,onePower]
theorem negOneIte (n:Nat) : (-1:R)^n=if Even n then 1 else -1 := by
  cases natParity n with
  | inl h => rw [if_pos h];exact evenNegOne h
  | inr h => rw [if_neg (fun he=>incompatible he h)];exact oddNegOne h
theorem negOneCongr {m n:Nat} (h:Even m↔Even n) : (-1:R)^m=(-1:R)^n := by
  cases natParity m with
  | inl hm => rw [evenNegOne hm,evenNegOne (h.mp hm)]
  | inr hm =>
    cases natParity n with
    | inl hn => exact False.elim (incompatible (h.mpr hn) hm)
    | inr hn => rw [oddNegOne hm,oddNegOne hn]
theorem negOneEqOne {n:Nat} (h:(-1:R)≠1) : (-1:R)^n=1↔Even n :=
  ⟨fun e=> (natParity n).elim id (fun ho=>False.elim (h ((oddNegOne ho).symm.trans e))),evenNegOne⟩
theorem negOneEqNegOne {n:Nat} (h:(-1:R)≠1) : (-1:R)^n= -1↔OddN n :=
  ⟨fun e=> (natParity n).elim (fun he=>False.elim (h (e.symm.trans (evenNegOne he)))) id,oddNegOne⟩
end NegPower
section Square
variable {R:Type u} [Monoid R]
theorem evenSquarePow {n:Nat} (h:Even n) (a:R) : IsSquare (a^n) := by
  obtain ⟨k,rfl⟩ := h
  exact ⟨a^k,addPower a k k⟩
theorem squarePower {a:R} (n:Nat) (h:IsSquare a) : IsSquare (a^n) := by
  obtain ⟨k,rfl⟩ := h
  exact ⟨k^n,commuteProductPower (show Commute k k from rfl) n⟩
end Square
section CharTwo
variable {R:Type u} [AddMonoidWithOne R]
theorem charTwoDouble (h:(Nat.cast 2:R)=0) (k:Nat) : ((k+k:Nat):R)=0 := by
  refine Peanlib.CloudNatCastMapPrime.propagate (fun k=>((k+k:Nat):R)=0) ?_ ?_ k
  · exact Nat.cast_zero
  · intro k ih
    have eq : k.succ+k.succ=k+k+2 := by rw [Nat.succ_add,Nat.add_succ]
    rw [eq,nAdd,ih];exact (zero_add _).trans h
theorem charTwoEven {n:Nat} (he:Even n) (h:(Nat.cast 2:R)=0) : (n:R)=0 := by
  obtain ⟨k,rfl⟩ := he;exact charTwoDouble h k
theorem charTwoOdd {n:Nat} (ho:OddN n) (h:(Nat.cast 2:R)=0) : (n:R)=1 := by
  obtain ⟨k,rfl⟩ := ho
  rw [double]; change (((k+k).succ:Nat):R) = 1; rw [Nat.cast_succ,charTwoDouble h,zero_add]
theorem charTwoCast (n:Nat) (h:(Nat.cast 2:R)=0) : (n:R)=0∨(n:R)=1 :=
  (natParity n).elim (fun he=>Or.inl (charTwoEven he h)) (fun ho=>Or.inr (charTwoOdd ho h))
theorem charTwoPair (n:Nat) (h:(Nat.cast 2:R)=0) :
  (Even n→(n:R)=0) ∧ (OddN n→(n:R)=1) :=
  ⟨fun he=>charTwoEven he h,fun ho=>charTwoOdd ho h⟩
end CharTwo
end Peanlib.CloudParityTransport
