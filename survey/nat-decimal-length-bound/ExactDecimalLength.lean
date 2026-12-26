import Arithmetic
import BitOddPAExact
import Mathlib.Data.Nat.Digits.Defs
namespace Peanlib.DecimalLengthExact
set_option maxHeartbeats 20000000
set_option maxRecDepth 8192

theorem nat_repr_len_aux (n b e : Nat) (hb : 0<b) : n<Nat.pow b (e+1) → n/b<Nat.pow b e := by
  intro h
  have hp : n < b * (Nat.pow b e) := by
    change n<Nat.pow b e*b at h
    exact Eq.mp (congrArg (fun q:Nat=>n<q) (Nat.mul_comm (Nat.pow b e) b)) h
  exact Replay.arithmetic b (n/b) (n%b) n (Nat.pow b e) (BitOddPA.Compare.splitNat hb n) hp

theorem basePositive (b e n:Nat) (he:0<e) (hn:n<Nat.pow b e) : 0<b := by
  cases b with
  | succ b=>exact Nat.succ_pos _
  | zero=>
    cases e with
    | zero=>exact False.elim (Nat.lt_irrefl 0 he)
    | succ e=>change n<0 at hn;exact False.elim (Nat.not_lt_zero _ hn)

theorem lengthBound (b f n e:Nat) (ds:List Char) (he:0<e) (hn:n<Nat.pow b e) :
    (Nat.toDigitsCore b f n ds).length ≤ ds.length+e := by
  induction f generalizing n e ds with
  | zero=>exact Nat.le_add_right _ _
  | succ f ih =>
    cases e with
    | zero=>exact False.elim (Nat.lt_irrefl 0 he)
    | succ e =>
      have hb:=basePositive b (e+1) n he hn
      have qb:=nat_repr_len_aux n b e hb hn
      change (if n/b=0 then Nat.digitChar (n%b)::ds
        else Nat.toDigitsCore b f (n/b) (Nat.digitChar (n%b)::ds)).length ≤ ds.length+(e+1)
      by_cases hz:n/b=0
      · rw [if_pos hz]
        exact Nat.add_le_add_left he ds.length
      · rw [if_neg hz]
        have he' : 0<e := by
          cases e with
          | zero=>exact False.elim (hz (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ qb)))
          | succ e=>exact Nat.succ_pos _
        have r:=ih (n/b) e (Nat.digitChar (n%b)::ds) he' qb
        change (Nat.toDigitsCore b f (n/b) (Nat.digitChar (n%b)::ds)).length≤ (ds.length+1)+e at r
        rw [Nat.add_assoc,Nat.add_comm 1 e] at r
        exact r

theorem toDigitsCore_length (b f n e:Nat) (he:0<e) (hn:n<Nat.pow b e) :
    (Nat.toDigitsCore b f n []).length≤e := by
  have h:=lengthBound b f n e [] he hn
  change (Nat.toDigitsCore b f n []).length≤0+e at h
  rw [Nat.zero_add] at h
  exact h

theorem toDigits_length (b n e:Nat) : 0<e → n<Nat.pow b e → (Nat.toDigits b n).length≤e :=
  toDigitsCore_length b (n+1) n e

end Peanlib.DecimalLengthExact
#print axioms Nat.toDigitsCore
#print axioms Nat.toDigits
#print axioms Nat.repr
#print axioms String.length_ofList
#print axioms Peanlib.DecimalLengthExact.nat_repr_len_aux
#print axioms Peanlib.DecimalLengthExact.toDigitsCore_length
#print axioms Peanlib.DecimalLengthExact.toDigits_length
