import ExactDigitArithmetic
namespace Peanlib.DigitArithmeticExact
open Peanlib.ScopeListSum
set_option maxHeartbeats 64000000

theorem splitLastCF (l:List Nat) (h:l≠[]) : ∃ pre:List Nat, l=pre++[l.getLast h] := by
  induction l with
  | nil=>exact False.elim (h rfl)
  | cons a l ih=>cases l with
    | nil=>exact ⟨[],rfl⟩
    | cons b l=>
      have hn:(b::l)≠[]:=fun e=>Nat.noConfusion (congrArg List.length e)
      obtain ⟨pre,e⟩:=ih hn
      exact ⟨a::pre,congrArg (List.cons a) e⟩
theorem appendLenCF (l r:List Nat) : (l++r).length=l.length+r.length := by
  induction l with
  | nil=>exact (Nat.zero_add r.length).symm
  | cons a l ih=>
    change (l++r).length+1=l.length.succ+r.length
    exact (congrArg Nat.succ ih).trans (Nat.succ_add l.length r.length).symm

theorem pow_length_le_mul_ofDigits {b:Nat} {l:List Nat} (hl:l≠[]) (hl2:l.getLast hl≠0) :
    Nat.pow (b+2) l.length≤(b+2)*hornerNat (b+2) l := by
  let B:=b+2
  let d:=l.getLast hl
  obtain ⟨pre,e⟩:=splitLastCF l hl
  let w:=Nat.pow B pre.length
  have leLast:1≤d:=Nat.pos_of_ne_zero hl2
  have len:l.length=pre.length+1:=(congrArg List.length e).trans (appendLenCF pre [d])
  have hlw:w≤w*d:=Nat.le_trans (Nat.le_of_eq (Nat.mul_one w).symm) (Nat.mul_le_mul_left w leLast)
  have hor:hornerNat B l=hornerNat B pre+w*d :=
    (congrArg (hornerNat B) e).trans (horner_exact_append (b:=B) (l1:=pre) (l2:=[d]))
  have lb:w≤hornerNat B l:=Nat.le_trans hlw (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq hor.symm))
  calc
    Nat.pow B l.length=Nat.pow B (pre.length+1):=congrArg (Nat.pow B) len
    _=w*B:=rfl
    _=B*w:=Nat.mul_comm _ _
    _≤B*hornerNat B l:=Nat.mul_le_mul_left _ lb
end Peanlib.DigitArithmeticExact
#print axioms Peanlib.DigitArithmeticExact.pow_length_le_mul_ofDigits
