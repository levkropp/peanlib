import ExactDigitTelescopeBase
import DigitLenPAExact
import Mathlib.Data.Nat.Digits.Lemmas
import Lean
namespace Peanlib.DigitTelescopeExact
open Peanlib.ScopeListSum
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

def cleanRangeSum (p n k :Nat) : Nat := sumNat ((List.range k).map (fun i=>n/Nat.pow p (i+1)))

theorem rangeSnocCF (a k:Nat) : List.range' a (k+1)=List.range' a k++[a+k] := by
  induction k generalizing a with
  | zero=>exact congrArg (fun t=>[t]) (Nat.add_zero a).symm
  | succ k ih=>
    change a::List.range' (a+1) (k+1)=a::(List.range' (a+1) k++[a+(k+1)])
    have e:(a+1)+k=a+(k+1):=(Nat.add_assoc a 1 k).trans (congrArg (a+·) (Nat.add_comm 1 k))
    exact congrArg (List.cons a) ((ih (a+1)).trans (congrArg (fun x=>List.range' (a+1) k++[x]) e))
theorem rangeLoopCF (k:Nat) (l:List Nat) : List.range.loop k l=List.range' 0 k++l := by
  induction k generalizing l with
  | zero=>rfl
  | succ k ih=>
    change List.range.loop k (k::l)=List.range' 0 (k+1)++l
    have e:List.range' 0 (k+1)=List.range' 0 k++[k]:=(rangeSnocCF 0 k).trans (congrArg (fun x=>List.range' 0 k++[x]) (Nat.zero_add k))
    exact (ih (k::l)).trans ((appendAssoc (List.range' 0 k) [k] l).symm.trans (congrArg (·++l) e.symm))
theorem appendNilCF (l:List Nat) : l++[]=l := by
  induction l with | nil=>rfl | cons a l ih=>exact congrArg (List.cons a) ih
theorem rangeCF (k:Nat) : List.range k=List.range' 0 k :=
  (rangeLoopCF k []).trans (appendNilCF _)
theorem sumAppendCF (l r:List Nat) : sumNat (l++r)=sumNat l+sumNat r := by
  induction l with
  | nil=>exact (Nat.zero_add _).symm
  | cons a l ih=>
    change a+sumNat (l++r)=a+sumNat l+sumNat r
    exact (congrArg (a+·) ih).trans (Nat.add_assoc _ _ _).symm
theorem rangeSumStep (p n k:Nat) : cleanRangeSum p n (k+1)=cleanRangeSum p n k+n/Nat.pow p (k+1) := by
  unfold cleanRangeSum
  rw [rangeCF (k+1),rangeCF k,rangeSnocCF 0 k,mapAppend,sumAppendCF]
  exact congrArg (sumNat ((List.range' 0 k).map (fun i=>n/Nat.pow p (i+1)))+·)
    ((congrArg (fun t=>n/Nat.pow p (t+1)+0) (Nat.zero_add k)).trans (Nat.add_zero _))
theorem divDivCF (n a b:Nat) (ha:0<a) (hb:0<b) : (n/a)/b=n/(a*b) := by
  let q:=n/a/b
  let r:=a*((n/a)%b)+n%a
  have rb:r<a*b := by
    unfold r
    have h:=Nat.add_lt_add_left (Nat.mod_lt n ha) (a*((n/a)%b))
    have h':a*((n/a)%b)+a≤a*b := by
      rw [←Nat.mul_succ]
      exact Nat.mul_le_mul_left a (Nat.mod_lt (n/a) hb)
    exact Nat.lt_of_lt_of_le h h'
  have E:(a*b)*q+r=n := calc
    (a*b)*q+r=a*(b*q+(n/a)%b)+n%a := by
      unfold q r;rw [Nat.mul_add,mulAssoc,Nat.add_assoc]
    _=a*(n/a)+n%a := congrArg (fun t=>a*t+n%a) (splitNat hb (n/a))
    _=n:=splitNat ha n
  have hp:0<a*b:=Nat.mul_pos ha hb
  exact (splitUnique rb (Nat.mod_lt n hp) (E.trans (splitNat hp n).symm)).1
theorem divOneCF (n:Nat) : n/1=n := by
  have h:=splitNat (Nat.succ_pos 0) n
  have mr:n%1=0:=Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.mod_lt n (Nat.succ_pos 0)))
  rw [Nat.one_mul,mr,Nat.add_zero] at h;exact h
theorem powPosCF (b:Nat) (hb:0<b) : ∀ i:Nat, 0<Nat.pow b i
  | 0=>Nat.succ_pos 0
  | i+1=>Nat.mul_pos (powPosCF b hb i) hb
theorem quotPowCF (p n:Nat) (hp:0<p) (i:Nat) : quotientScan p n i=n/Nat.pow p i := by
  induction i with
  | zero=>exact (divOneCF n).symm
  | succ i ih=>exact (congrArg (·/p) ih).trans (divDivCF n (Nat.pow p i) p (powPosCF p hp i) hp)
theorem qsumRangeCF (p n:Nat) (hp:0<p) (i:Nat) : qsum p n i=cleanRangeSum p n i := by
  induction i with
  | zero=>rfl
  | succ i ih=>
    exact (congrArg₂ Nat.add ih (quotPowCF p n hp (i+1))).trans (rangeSumStep p n i).symm
theorem replicateSumOne (n:Nat) : sumNat (List.replicate n 1)=n := by
  induction n with
  | zero=>rfl
  | succ n ih=>exact (congrArg (1+·) ih).trans (Nat.add_comm 1 n)
theorem zeroDivCF (a:Nat) (hp:0<a) : 0/a=0 := by
  have h:=splitNat hp 0
  have b: a*(0/a)≤0:=Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq h)
  have ez:=Nat.eq_zero_of_le_zero b
  have p:0/a≤a*(0/a):=Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ hp)
  exact Nat.eq_zero_of_le_zero (Nat.le_trans p (Nat.le_of_eq ez))

theorem logDigitSumExact (p n:Nat) :
    (p-1)*cleanRangeSum p n (DigitLenPA.Compare.floorLog p n).succ=n-sumNat (cleanDigits p n) := by
  cases p with
  | zero=>
    cases n with
    | zero=>exact Nat.zero_mul _
    | succ n=>exact (Nat.zero_mul _).trans (readSub (Nat.add_zero (n+1)))
  | succ p=>cases p with
    | zero=>
      exact (Nat.zero_mul _).trans ((readSub (Nat.add_zero n)).trans (congrArg (fun v=>n-v) (replicateSumOne n).symm)) 
    | succ p=>
      let b:=p+2
      have bp:0<b:=Nat.succ_pos _
      by_cases hz:n=0
      · subst n
        rw [DigitLenPA.Compare.floorZero,cleanDigitsZero]
        change (b-1)*(0/Nat.pow b 1+0)=0
        rw [zeroDivCF _ (powPosCF b bp 1),Nat.add_zero,Nat.mul_zero]
      · have len:(cleanDigits b n).length=(DigitLenPA.Compare.floorLog b n).succ :=
          DigitLenPA.DigitLengthExact.exactLog b n (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le p))) hz
        have h:=telescope (p+1) n (Nat.succ_le_succ (Nat.zero_le p))
        have hq:=qsumRangeCF b n bp (cleanDigits b n).length
        have e:(p+1)*cleanRangeSum b n (DigitLenPA.Compare.floorLog b n).succ+sumNat (cleanDigits b n)=n:=
          ((congrArg (fun x=>(p+1)*x+sumNat (cleanDigits b n)) (hq.trans (congrArg (cleanRangeSum b n) len))).symm).trans h
        change (p+1)*cleanRangeSum b n (DigitLenPA.Compare.floorLog b n).succ=n-sumNat (cleanDigits b n)
        exact readSub ((Nat.add_comm _ _).trans e)

end Peanlib.DigitTelescopeExact
#print axioms Peanlib.DigitTelescopeExact.logDigitSumExact
