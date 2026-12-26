import ExactBinaryDigits
import Mathlib.Data.Nat.Bits
namespace Peanlib.BitListExact
open Peanlib.BinaryDigitsExact
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384

theorem zeroList (n : Nat) (h : n = 0) : cleanBits n = [] := by
  subst n
  have e := Peanlib.BinaryDigitsExact.digits_two_eq_bits 0
  change [] = (cleanBits 0).map (fun b:Bool=>cond b 1 0) at e
  cases h : cleanBits 0 with
  | nil => rfl
  | cons v vs => rw [h] at e; cases e

theorem zero_bits : cleanBits 0 = [] := zeroList 0 rfl

theorem bitQR (b : Bool) (n : Nat) :
    (Nat.bit b n)/2=n ∧ (Nat.bit b n)%2=b.toNat := by
  have eq := (BitOddPA.Compare.splitNat (by decide : 0<2) (Nat.bit b n)).trans
    (BitOddPA.BitView.codeBit b n)
  exact BitOddPA.Compare.splitUnique (Nat.mod_lt _ (by decide : 0<2))
    (Nat.lt_of_le_of_lt (BitOddPA.BitView.codeBound b) (by decide : 1<2)) eq

theorem bitNZ (n : Nat) (b : Bool) (h : n=0 → b=true) : Nat.bit b n ≠ 0 := by
  intro e
  have qr := bitQR b n
  have hn : n=0 := qr.1.symm.trans (congrArg (fun x:Nat=>x/2) e)
  have hb : b.toNat=0 := qr.2.symm.trans (congrArg (fun x:Nat=>x%2) e)
  have bf : b=false := (BitOddPA.BitView.codeEq b false).mpr hb
  exact Bool.noConfusion (bf.symm.trans (h hn))

theorem bits_append_bit (n : Nat) (b : Bool) (hn : n=0 → b=true) : cleanBits (Nat.bit b n)=b :: cleanBits n := by
  have eq := bitQR b n
  have odd : BitOddPA.BitView.cleanBodd (Nat.bit b n)=b :=
    (BitOddPA.BitView.codeEq _ _).mpr ((BitOddPA.StructuralExtra.exact _).symm.trans eq.2)
  have shift : Nat.bit b n >>> 1=n := eq.1
  rw [bitsStepEq _ (bitNZ n b hn),odd,shift]

theorem bit0_bits (n : Nat) (hn : n≠0) : cleanBits (2*n)=false :: cleanBits n := by
  exact bits_append_bit n false (fun h=>False.elim (hn h))

theorem bit1_bits (n : Nat) : cleanBits (2*n+1)=true :: cleanBits n := bits_append_bit n true (fun _=>rfl)

theorem one_bits : cleanBits 1=[true] := by rw [show (1:Nat)=2*0+1 from rfl,bit1_bits,zero_bits]

theorem bodd_eq_bits_head (n : Nat) : BitOddPA.BitView.cleanBodd n=(cleanBits n).headI := by
  by_cases h:n=0
  · subst n; rw [zero_bits];rfl
  · rw [bitsStepEq n h];rfl

theorem div2_bits_eq_tail (n : Nat) : cleanBits (Nat.div2 n)=(cleanBits n).tail := by
  by_cases h:n=0
  · subst n; change cleanBits 0=(cleanBits 0).tail; rw [zero_bits];rfl
  · rw [bitsStepEq n h]
    rfl
end Peanlib.BitListExact
#print axioms Peanlib.BitListExact.zero_bits
#print axioms Peanlib.BitListExact.bits_append_bit
#print axioms Peanlib.BitListExact.bit0_bits
#print axioms Peanlib.BitListExact.bit1_bits
#print axioms Peanlib.BitListExact.one_bits
#print axioms Peanlib.BitListExact.bodd_eq_bits_head
#print axioms Peanlib.BitListExact.div2_bits_eq_tail
