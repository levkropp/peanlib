import Arithmetic
import RatFloorSupport
import Mathlib.Data.Rat.Floor
namespace Peanlib.RatFloorExtra
open Peanlib.RatCoreBridge Peanlib.RatDivisionBridge Peanlib.RatFloorSupport Peanlib.SignedDiv Peanlib.SignedEncoding Peanlib.Compare
set_option linter.unusedVariables false
set_option linter.deprecated false

theorem addSubRight (a b : Int) : Int.sub (Int.add a b) b = a := by
  change a+b-b=a
  rw [Int.sub_eq_add_neg]
  let A := encode a
  let B := encode b
  have h : Eqv (rawAdd (rawAdd A B) (rawNeg B)) A := by
    change ((A.pos+B.pos)+B.neg)+A.neg=((A.neg+B.neg)+B.pos)+A.pos
    calc
      _ = (A.pos+(B.pos+B.neg))+A.neg := congrArg (fun z : Nat => z+A.neg) (Nat.add_assoc _ _ _)
      _ = ((B.pos+B.neg)+A.pos)+A.neg := congrArg (fun z : Nat => z+A.neg) (Nat.add_comm _ _)
      _ = (B.pos+B.neg)+(A.pos+A.neg) := Nat.add_assoc _ _ _
      _ = (B.neg+B.pos)+(A.neg+A.pos) := congrArg₂ Nat.add (Nat.add_comm _ _) (Nat.add_comm _ _)
      _ = ((B.neg+B.pos)+A.neg)+A.pos := (Nat.add_assoc _ _ _).symm
      _ = (A.neg+(B.neg+B.pos))+A.pos := congrArg (fun z : Nat => z+A.pos) (Nat.add_comm _ _)
      _ = _ := congrArg (fun z : Nat => z+A.pos) (Nat.add_assoc _ _ _).symm
  have l := add_correct (rawAdd A B) (rawNeg B) (add_correct A B (decode_encode a) (decode_encode b)) (neg_correct B (decode_encode b))
  exact l.symm.trans (((eqv_iff _ _).mp h).trans (decode_encode a))

theorem mod_floor {n : Int} {d : Nat} : Int.emod n (Int.ofNat d) = Int.sub n (Int.mul (Int.ofNat d) (Rat.floor (rdiv Replay.arithmetic.1 (rint n) (rnat d)))) := by
  have c := Replay.arithmetic
  rw [floorDiv c.1 c.2.1 c.2.2.1 n d]
  let t := Int.mul (Int.ofNat d) (Int.ediv n (Int.ofNat d))
  exact ((congrArg (fun z : Int => Int.sub z t) (edivDecompose n (Int.ofNat d))).trans (addSubRight _ _)).symm

theorem coprimeRem {n d : Nat} (h : Nat.Coprime n d) : Nat.Coprime (n%d) d := by
  cases d with
  | zero =>
    rw [modZero]
    exact h
  | succ k =>
    let d := k+1
    have hp : 0<d := Nat.succ_pos k
    apply Peanlib.RatProductBridge.coprimeFromGraph
    intro k hr hd
    obtain ⟨a,ha⟩ := hr
    obtain ⟨b,hb⟩ := hd
    apply reducedRealize n d h k _ ⟨b,hb⟩
    refine ⟨b*(n/d)+a,?_⟩
    rw [Nat.mul_add, ← mulAssoc, hb,ha]
    exact splitNat hp n

theorem coprime_floor {n d : Nat} (h : Nat.Coprime n d) : Nat.Coprime (Int.sub (Int.ofNat n) (Int.mul (Int.ofNat d) (Rat.floor (rdiv Replay.arithmetic.1 (rnat n) (rnat d))))).natAbs d := by
  change Nat.Coprime (Int.sub (Int.ofNat n) (Int.mul (Int.ofNat d) (Rat.floor (rdiv Replay.arithmetic.1 (rint (Int.ofNat n)) (rnat d))))).natAbs d
  rw [← mod_floor (n := Int.ofNat n) (d := d)]
  change Nat.Coprime (n%d) d
  exact coprimeRem h
end Peanlib.RatFloorExtra
#print axioms Peanlib.RatFloorExtra.addSubRight
#print axioms Peanlib.RatFloorExtra.mod_floor
#print axioms Peanlib.RatFloorExtra.coprimeRem
#print axioms Peanlib.RatFloorExtra.coprime_floor
