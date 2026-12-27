import CastMapPrimePort
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Algebra.Ring.Int.Defs
namespace Peanlib.CloudIntCastArithmetic
open Peanlib.CloudNatCastMapPrime
universe u
set_option linter.unusedSectionVars false
-- This direct projection was independently verified in the 16 clean signed
-- centrality originals: the derived SubtractionMonoid path used propext.
local instance cleanNeg {R : Type u} [g : AddGroupWithOne R] : Neg R :=
  g.toAddGroup.toSubNegMonoid.toNeg
local instance cleanZero {R : Type u} [g : AddGroupWithOne R] : Zero R :=
  g.toAddMonoidWithOne.toAddMonoid.toAddZeroClass.toZero
local instance cleanSub {R : Type u} [g : AddGroupWithOne R] : Sub R :=
  g.toAddGroup.toSubNegMonoid.toSub
local instance cleanZSMul {R : Type u} [g : AddGroupWithOne R] : ZSMul R :=
  g.toAddGroup.toSubNegMonoid.toZSMul

theorem negSuccCF {R : Type u} [AddGroupWithOne R] (n : Nat) :
    ((Int.negSucc n : Int) : R) = -(Nat.cast n.succ : R) := AddGroupWithOne.intCast_negSucc n

theorem nAdd {R : Type u} [AddMonoidWithOne R] (m n : Nat) :
    ((m+n : Nat) : R) = (m : R)+n := by
  refine propagate (fun k => ((m+k : Nat) : R) = (m : R)+k) ?_ ?_ n
  · rw [Nat.add_zero,Nat.cast_zero,add_zero]
  · intro k h; rw [Nat.add_succ,Nat.cast_succ,h,Nat.cast_succ,add_assoc]

theorem natSubAddCF {m n : Nat} (h : m ≤ n) : n-m+m=n := by
  induction m generalizing n with
  | zero => rw [Nat.sub_zero,Nat.add_zero]
  | succ m ih =>
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ n => rw [Nat.succ_sub_succ_eq_sub,Nat.add_succ,ih (Nat.le_of_succ_le_succ h)]

theorem nSub {R : Type u} [AddGroupWithOne R] {m n : Nat} (h : m ≤ n) :
    ((n-m : Nat) : R) = (n : R)-m := by
  have e : ((n-m : Nat) : R)+(m : R)=(n : R) := (nAdd (n-m) m).symm.trans (congrArg (Nat.cast : Nat→R) (natSubAddCF h))
  calc
    ((n-m : Nat) : R) = (((n-m : Nat) : R)+(m : R))+(-(m : R)) := (add_neg_cancel_right _ _).symm
    _ = (n : R)+(-(m : R)) := congrArg (fun y : R => y+(-(m : R))) e
    _ = (n : R)-m := (sub_eq_add_neg _ _).symm

theorem nPred {R : Type u} [AddGroupWithOne R] : ∀ {n : Nat}, 0<n →
    ((n-1 : Nat) : R) = (n : R)-1 := by
  intro n h
  exact (nSub (show 1≤n from h)).trans (congrArg (fun x : R => (n : R)-x) Nat.cast_one)

theorem natSubZeroCF {m n : Nat} (h : m≤n) : m-n=0 := by
  induction m generalizing n with
  | zero => exact Nat.zero_sub _
  | succ m ih =>
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ n => rw [Nat.succ_sub_succ_eq_sub,ih (Nat.le_of_succ_le_succ h)]

theorem ofNatCF {R : Type u} [AddGroupWithOne R] (n : Nat) :
    ((Int.ofNat n : Int) : R) = (n : R) := AddGroupWithOne.intCast_ofNat n

section Add
variable {R : Type u} [AddGroupWithOne R]
theorem iSubNatNat (m n : Nat) : ((Int.subNatNat m n : Int) : R) = (m : R)-n := by
  unfold Int.subNatNat
  cases e : n-m with
  | zero =>
    rw [ofNatCF]
    exact nSub (R:=R) (Nat.le_of_sub_eq_zero e)
  | succ k =>
    have lt : m<n := by
      cases Nat.lt_or_ge m n with
      | inl h => exact h
      | inr h => exact False.elim ((fun (hh : Nat.succ k = 0) => nomatch hh) (e.symm.trans (natSubZeroCF h)))
    rw [negSuccCF]
    change -(Nat.cast (k+1) : R) = (m : R)-n
    rw [← e, nSub (R:=R) (Nat.le_of_lt lt),sub_eq_add_neg,neg_add_rev,neg_neg,←sub_eq_add_neg]

theorem castPosNegComm (m n : Nat) : (n : R)-(m : R) = -(m : R)+(n : R) := by
  have e : (n : R)+(m : R)=(m : R)+(n : R) :=
    (nAdd n m).symm.trans ((congrArg (Nat.cast : Nat→R) (Nat.add_comm n m)).trans (nAdd m n))
  have h1 : ((n : R)-(m : R))+(m : R)=(n : R) := by
    rw [sub_eq_add_neg,add_assoc,neg_add_cancel,add_zero]
  have h2 : (-(m : R)+(n : R))+(m : R)=(n : R) := by
    rw [add_assoc,e,←add_assoc,neg_add_cancel,zero_add]
  have h := congrArg (fun x : R => x + -(m : R)) (h1.trans h2.symm)
  rw [add_neg_cancel_right, add_neg_cancel_right] at h
  exact h

theorem iAdd : ∀ m n : Int, ((m+n : Int) : R) = (m : R)+n
  | (m : Nat), (n : Nat) => by
    change ((Int.ofNat (m+n) : Int) : R) = ((Int.ofNat m : Int):R)+((Int.ofNat n : Int):R)
    rw [ofNatCF,ofNatCF,ofNatCF]
    exact nAdd m n
  | (m : Nat), Int.negSucc n => by
    rw [Int.ofNat_add_negSucc,iSubNatNat,Int.cast_natCast,negSuccCF,sub_eq_add_neg]
  | Int.negSucc m, (n : Nat) => by
    rw [Int.negSucc_add_ofNat,iSubNatNat,Int.cast_natCast,negSuccCF]
    exact castPosNegComm m.succ n
  | Int.negSucc m, Int.negSucc n => by
    rw [Int.negSucc_add_negSucc,negSuccCF,negSuccCF,negSuccCF,←neg_add_rev,←nAdd]
    have e : (m+n+1+1 : Nat)=n+1+(m+1) := by
      calc
        m+n+1+1 = n+m+1+1 := congrArg (fun t : Nat => t+1+1) (Nat.add_comm m n)
        _ = (n+(m+1))+1 := congrArg (fun t : Nat => t+1) (Nat.add_assoc n m 1)
        _ = n+(m+1+1) := Nat.add_assoc n (m+1) 1
        _ = n+(1+(m+1)) := congrArg (Nat.add n) (Nat.add_comm (m+1) 1)
        _ = n+1+(m+1) := (Nat.add_assoc n 1 (m+1)).symm
    exact congrArg (fun k : Nat => -(Nat.cast k : R)) e

theorem iZero : ((Int.ofNat 0 : Int) : R)=0 :=
  (AddGroupWithOne.intCast_ofNat 0).trans Nat.cast_zero

theorem iNeg : ∀ n : Int, ((-n : Int) : R)=-(n:R)
  | Int.ofNat 0 => by
    change ((Int.ofNat 0 : Int):R)= -((Int.ofNat 0 : Int):R)
    rw [iZero]
    have e := neg_add_cancel (0 : R)
    rw [add_zero] at e
    exact e.symm
  | Int.ofNat (n+1) => by
    change ((Int.negSucc n : Int):R) = -((Int.ofNat (n+1):Int):R)
    rw [negSuccCF,ofNatCF]
  | Int.negSucc n => by rw [Int.neg_negSucc,Int.cast_natCast,negSuccCF,neg_neg]

theorem iSub (m n : Int) : ((m-n : Int) : R) = (m : R)-n := by
  rw [Int.sub_eq_add_neg,iAdd,iNeg,←sub_eq_add_neg]

theorem evenInt {n : Int} (h : Even n) : Even (n : R) := by
  obtain ⟨k,e⟩ := h
  refine ⟨(k : R),?_⟩
  rw [e]; exact iAdd k k

end Add

section Char
variable {α : Type u} [AddGroupWithOne α] [CharZero α]

theorem positiveNegativeImpossible (m n : Nat) (h : (m : α)=-(n.succ : α)) : False := by
  have e : (m : α)+(n.succ : α)=0 := by rw [h,neg_add_cancel]
  have ec : ((m+n.succ : Nat) : α)=0 := (nAdd m n.succ).trans e
  have impossible : (m+n).succ = 0 := CharZero.cast_injective (ec.trans (Nat.cast_zero (R:=α)).symm)
  exact nomatch impossible

theorem iInj {m n : Int} : (m : α)=n ↔ m=n := by
  constructor
  · intro h
    cases m with
    | ofNat m =>
      cases n with
      | ofNat n =>
        have e := (ofNatCF (R:=α) m).symm.trans (h.trans (ofNatCF (R:=α) n))
        exact congrArg Int.ofNat (CharZero.cast_injective e)
      | negSucc n =>
        rw [ofNatCF,negSuccCF] at h
        exact False.elim (positiveNegativeImpossible m n h)
    | negSucc m =>
      cases n with
      | ofNat n =>
        rw [negSuccCF,ofNatCF] at h
        exact False.elim (positiveNegativeImpossible n m h.symm)
      | negSucc n =>
        rw [negSuccCF,negSuccCF] at h
        have he := congrArg Neg.neg h
        rw [neg_neg,neg_neg] at he
        exact congrArg Int.negSucc (Nat.succ.inj (CharZero.cast_injective he))
  · intro h; exact congrArg (Int.cast : Int→α) h

theorem iInjective : Function.Injective (Int.cast : Int→α) := fun _ _ h => iInj.mp h

-- Explicit Int constructor zero may normalize the actual raw source spelling.
theorem iEqZero {n : Int} : (n : α)=0 ↔ n=Int.ofNat 0 := by
  rw [← (iZero (R:=α))]
  exact iInj

theorem iNeZero {n : Int} : (n : α)≠0 ↔ n≠Int.ofNat 0 :=
  ⟨fun h e => h (iEqZero.mpr e),fun h e => h (iEqZero.mp e)⟩

theorem iEqOne {n : Int} : (n : α)=1 ↔ n=1 := by rw [← Int.cast_one];exact iInj
theorem iNeOne {n : Int} : (n : α)≠1 ↔ n≠1 :=
  ⟨fun h e => h (iEqOne.mpr e),fun h e => h (iEqOne.mp e)⟩
end Char

section Mul
variable {α : Type u} [NonAssocRing α]
theorem nMul (m n : Nat) : ((m*n : Nat) : α) = (m : α)*n := by
  refine propagate (fun k => ((m*k : Nat) : α) = (m : α)*k) ?_ ?_ n
  · rw [Nat.mul_zero,Nat.cast_zero,mul_zero]
  · intro k h; rw [Nat.mul_succ,nAdd,h,Nat.cast_succ,mul_add,mul_one]

theorem iMul : ∀ m n : Int, ((m*n : Int) : α) = (m : α)*n
  | (m : Nat), (n : Nat) => by
    rw [Int.ofNat_mul_ofNat,Int.cast_natCast,Int.cast_natCast,Int.cast_natCast]
    exact nMul m n
  | (m : Nat), Int.negSucc n => by
    rw [Int.ofNat_mul_negSucc,iNeg,Int.cast_natCast,Int.cast_natCast,negSuccCF,nMul,mul_neg]
  | Int.negSucc m, (n : Nat) => by
    rw [Int.negSucc_mul_ofNat,iNeg,Int.cast_natCast,negSuccCF,Int.cast_natCast,nMul,neg_mul]
  | Int.negSucc m, Int.negSucc n => by
    rw [Int.negSucc_mul_negSucc,Int.ofNat_mul_ofNat,Int.cast_natCast,negSuccCF,negSuccCF,nMul,neg_mul,mul_neg,neg_neg]
end Mul

section Ring
variable {α : Type u} [Ring α]
theorem oddInt {n : Int} (h : ∃ k : Int, n = Int.add (Int.mul (Int.ofNat 2) k) (Int.ofNat 1)) :
    ∃ k : α, (n : α) = (Nat.cast 2 : α) * k + 1 := by
  obtain ⟨k,e⟩ := h
  refine ⟨(k : α),?_⟩
  rw [e]
  change ((Int.ofNat 2*k+Int.ofNat 1 : Int):α) = (Nat.cast 2:α)*(k:α)+1
  rw [iAdd,iMul,ofNatCF,ofNatCF,Nat.cast_one]

theorem iDvdCast (m n : Int) (h : m ∣ n) : (m : α) ∣ (n : α) := by
  obtain ⟨k,e⟩ := h
  refine ⟨(k : α),?_⟩
  rw [e,iMul]
end Ring
end Peanlib.CloudIntCastArithmetic
#print axioms Peanlib.CloudIntCastArithmetic.nSub
#print axioms Peanlib.CloudIntCastArithmetic.nPred
#print axioms Peanlib.CloudIntCastArithmetic.iSubNatNat
#print axioms Peanlib.CloudIntCastArithmetic.iAdd
#print axioms Peanlib.CloudIntCastArithmetic.iSub
#print axioms Peanlib.CloudIntCastArithmetic.evenInt
#print axioms Peanlib.CloudIntCastArithmetic.iInj
#print axioms Peanlib.CloudIntCastArithmetic.iInjective
#print axioms Peanlib.CloudIntCastArithmetic.iEqZero
#print axioms Peanlib.CloudIntCastArithmetic.iNeZero
#print axioms Peanlib.CloudIntCastArithmetic.iEqOne
#print axioms Peanlib.CloudIntCastArithmetic.iNeOne
#print axioms Peanlib.CloudIntCastArithmetic.iMul
#print axioms Peanlib.CloudIntCastArithmetic.oddInt
#print axioms Peanlib.CloudIntCastArithmetic.iDvdCast
