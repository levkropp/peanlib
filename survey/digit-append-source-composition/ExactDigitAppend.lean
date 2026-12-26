import ExactDigitRecurrence
import Mathlib.Data.Nat.Digits.Lemmas
namespace Peanlib.DigitAppendExact
open Peanlib.ScopeListSum Peanlib.DigitRecurrenceExact
set_option maxHeartbeats 64000000

theorem repAppend (x a b:Nat) : List.replicate a x++List.replicate b x=List.replicate (a+b) x := by
  induction a with
  | zero => exact congrArg (fun k=>List.replicate k x) (Nat.zero_add b).symm
  | succ a ih =>
    change x::(List.replicate a x++List.replicate b x)=List.replicate (a.succ+b) x
    exact (congrArg (List.cons x) ih).trans (congrArg (fun k=>List.replicate k x) (Nat.succ_add a b).symm)
theorem onePower : ∀ k:Nat, Nat.pow 1 k=1
  | 0=>rfl
  | k+1=> (congrArg (·*1) (onePower k)).trans (Nat.mul_one 1)
theorem positivePower (b:Nat) (hb:0<b) : ∀ k:Nat, 0<Nat.pow b k
  | 0=>Nat.succ_pos 0
  | k+1=>Nat.mul_pos (positivePower b hb k) hb

theorem powAddCF (b a k:Nat) : Nat.pow b (a+k)=Nat.pow b a*Nat.pow b k := by
  induction k with
  | zero => exact (Nat.mul_one _).symm
  | succ k ih => exact (congrArg (·*b) ih).trans (mulAssoc _ _ _)
theorem digitAppendRegular (b:Nat) (hb:1<b) (m:Nat) (n:Nat) :
    cleanDigits b n++cleanDigits b m=cleanDigits b (n+Nat.pow b (cleanDigits b n).length*m) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hz:n=0
    · subst n
      rw [cleanDigitsZero]
      change cleanDigits b m=cleanDigits b (0+1*m)
      exact congrArg (cleanDigits b) ((Nat.zero_add (1*m)).trans (Nat.one_mul m)).symm
    · have hn:=Nat.pos_of_ne_zero hz
      have bp:=Nat.lt_trans (Nat.succ_pos 0) hb
      let q:=n/b;let d:=n%b
      let f:=Nat.pow b (cleanDigits b q).length
      have en:d+b*q=n:=(Nat.add_comm _ _).trans (splitNat bp n)
      have dig:cleanDigits b n=d::cleanDigits b q:=stepCF hb hn
      have len:(cleanDigits b n).length=(cleanDigits b q).length+1:=congrArg List.length dig
      have p:Nat.pow b (cleanDigits b n).length=f*b := (congrArg (Nat.pow b) len).trans rfl
      have re:n+Nat.pow b (cleanDigits b n).length*m=d+b*(q+f*m) := by
        calc
          n+Nat.pow b (cleanDigits b n).length*m=(d+b*q)+(f*b)*m :=
            congrArg₂ Nat.add en.symm (congrArg (·*m) p)
          _=d+(b*q+(f*b)*m) := Nat.add_assoc _ _ _
          _=d+(b*q+b*(f*m)) := congrArg (fun x=>d+(b*q+x))
            ((congrArg (·*m) (Nat.mul_comm f b)).trans (mulAssoc b f m))
          _=d+b*(q+f*m) := congrArg (d+·) (Nat.mul_add b q (f*m)).symm
      have hxy:d≠0∨q+f*m≠0 := by
        by_cases hd:d=0
        · refine .inr ?_
          intro e
          have hq:q=0:=Nat.eq_zero_of_le_zero (e ▸ Nat.le_add_right q (f*m))
          have impossible: n=0:=en.symm.trans (congrArg₂ Nat.add hd ((congrArg (b*·) hq).trans (Nat.mul_zero b)))
          exact hz impossible
        · exact .inl hd
      have sq:q<n:=digitDecrease hb hn
      calc
        cleanDigits b n++cleanDigits b m=(d::cleanDigits b q)++cleanDigits b m := congrArg (·++cleanDigits b m) dig
        _=d::(cleanDigits b q++cleanDigits b m) := rfl
        _=d::cleanDigits b (q+f*m) := congrArg (List.cons d) (ih q sq)
        _=cleanDigits b (d+b*(q+f*m)) := (digits_exact_add b hb d (q+f*m) (Nat.mod_lt n bp) hxy).symm
        _=cleanDigits b (n+Nat.pow b (cleanDigits b n).length*m) := congrArg (cleanDigits b) re.symm

theorem digits_append_digits {b m n:Nat} (hb:0<b) :
    cleanDigits b n++cleanDigits b m=cleanDigits b (n+Nat.pow b (cleanDigits b n).length*m) := by
  cases b with
  | zero=>exact False.elim (Nat.not_lt_zero _ hb)
  | succ b=>cases b with
    | zero=>
      change List.replicate n 1++List.replicate m 1=List.replicate (n+Nat.pow 1 (List.replicate n 1).length*m) 1
      have h:Nat.pow 1 (List.replicate n 1).length*m=m := (congrArg (·*m) (onePower _)).trans (Nat.one_mul _)
      exact (repAppend 1 n m).trans (congrArg (fun x=>List.replicate (n+x) 1) h.symm)
    | succ b=> exact digitAppendRegular (b+2) (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))) m n

theorem shiftCF (b k m:Nat) (hb:1<b) (hm:0<m) :
    cleanDigits b (Nat.pow b k*m)=List.replicate k 0++cleanDigits b m := by
  have bp:=Nat.lt_trans (Nat.succ_pos 0) hb
  induction k with
  | zero=>change cleanDigits b (1*m)=cleanDigits b m;exact congrArg (cleanDigits b) (Nat.one_mul m)
  | succ k ih=>
    have e:Nat.pow b (k+1)*m=0+b*(Nat.pow b k*m) :=
      ((congrArg (·*m) (Nat.mul_comm (Nat.pow b k) b)).trans (mulAssoc b (Nat.pow b k) m)).trans (Nat.zero_add _).symm
    have pos:0<Nat.pow b k*m:=Nat.mul_pos (positivePower b bp k) hm
    have hxy:0≠0∨Nat.pow b k*m≠0:=.inr (Nat.ne_of_gt pos)
    exact (congrArg (cleanDigits b) e).trans ((digits_exact_add b hb 0 (Nat.pow b k*m) bp hxy).trans (congrArg (List.cons 0) ih))
theorem digits_append_zeroes_append_digits {b k m n:Nat} (hb:1<b) (hm:0<m) :
    cleanDigits b n++List.replicate k 0++cleanDigits b m=cleanDigits b (n+Nat.pow b ((cleanDigits b n).length+k)*m) := by
  have bp:=Nat.lt_trans (Nat.succ_pos 0) hb
  have ex:Nat.pow b (cleanDigits b n).length*(Nat.pow b k*m)=Nat.pow b ((cleanDigits b n).length+k)*m:=
    ((mulAssoc (Nat.pow b (cleanDigits b n).length) (Nat.pow b k) m).symm).trans
      (congrArg (·*m) (powAddCF b (cleanDigits b n).length k).symm)
  exact (appendAssoc _ _ _).trans
    ((congrArg (cleanDigits b n++·) (shiftCF b k m hb hm).symm).trans
      ((digits_append_digits (m:=Nat.pow b k*m) (n:=n) bp).trans (congrArg (fun v=>cleanDigits b (n+v)) ex)))
end Peanlib.DigitAppendExact
#print axioms Peanlib.DigitAppendExact.digits_append_digits
#print axioms Peanlib.DigitAppendExact.digits_append_zeroes_append_digits
