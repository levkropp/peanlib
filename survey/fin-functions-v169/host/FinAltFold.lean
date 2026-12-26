import Mathlib.Algebra.BigOperators.Fin
import MatrixSupport
import ReflectionSupport
import FinBigOps
import FinTakeFold
open Peanlib.FinTupleCons Peanlib.ScopeListSum Peanlib.MatrixDotFinite Peanlib.MatrixReflectionFinite Peanlib.FinBigOps Peanlib.FinTakeFold
namespace Peanlib.FinAltFold
universe u
theorem undo (x z : Nat) : x+z-x=z := by
  induction x with
  | zero => exact Nat.zero_add z
  | succ x ih => exact (congrArg (fun a => a-x.succ) (Nat.succ_add x z)).trans ((Nat.succ_sub_succ (x+z) x).trans ih)

theorem readSub {a b z : Nat} (h : a+z=b) : z=b-a := (undo a z).symm.trans (congrArg (fun w => w-a) h)

theorem smaller {m a b r s : Nat} (hlt : a < b) (h : r < m) : m*a+r < m*b+s :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left h (m*a))
    (Nat.le_trans (Nat.mul_le_mul_left m hlt) (Nat.le_add_right _ _))

theorem splitUnique {m a b r s : Nat} (hr : r<m) (hs : s<m) (he : m*a+r=m*b+s) : a=b ∧ r=s := by
  have e : a=b := by
    apply Nat.le_antisymm
    · exact Nat.le_of_not_gt (fun h => Nat.not_lt_of_ge (Nat.le_of_eq he) (smaller h hs))
    · exact Nat.le_of_not_gt (fun h => Nat.not_lt_of_ge (Nat.le_of_eq he.symm) (smaller h hr))
  subst b
  exact ⟨rfl,(readSub he).trans (undo _ _)⟩

theorem addSub {x y : Nat} (h : x≤y) : x+(y-x)=y := by
  obtain ⟨z,e⟩ := Nat.le.dest h
  exact (congrArg (fun v => x+v) (readSub e)).symm.trans e

theorem splitFuel (m : Nat) (hm : 0<m) (fuel n : Nat) (hn : n<fuel) :
    m * Nat.div.go m hm fuel n hn + Nat.modCore.go m hm fuel n hn = n := by
  induction fuel generalizing n with
  | zero => exact False.elim (Nat.not_lt_zero _ hn)
  | succ k ih =>
    rw [Nat.div.go,Nat.modCore.go]
    by_cases h : m≤n
    · rw [dif_pos h,dif_pos h,Nat.mul_succ,Nat.add_comm (_ * _),Nat.add_assoc]
      exact (congrArg (fun r => m+r) (ih _ (Nat.div_rec_fuel_lemma hm h hn))).trans (addSub h)
    · rw [dif_neg h,dif_neg h]; exact Nat.zero_add _

theorem splitCore {m : Nat} (hm : 0<m) (n : Nat) : m*(n/m)+Nat.modCore n m=n := by
  change m*Nat.div n m+Nat.modCore n m=n
  unfold Nat.div Nat.modCore
  rw [dif_pos hm,dif_pos hm]
  exact splitFuel m hm _ n _

theorem remSmall {m n : Nat} (h : n<m) : Nat.modCore n m=n := by
  have hm : 0<m := Nat.lt_of_le_of_lt (Nat.zero_le n) h
  unfold Nat.modCore
  rw [dif_pos hm,Nat.modCore.go,dif_neg (Nat.not_le_of_lt h)]

theorem splitNat {m : Nat} (hm : 0<m) (n : Nat) : m*(n/m)+n%m=n := by
  have e : n%m=Nat.modCore n m := by
    cases n with
    | zero => exact (remSmall hm).symm
    | succ n =>
      change (if m≤n.succ then Nat.modCore n.succ m else n.succ)=_
      by_cases h : m≤n.succ
      · exact if_pos h
      · exact (if_neg h).trans (remSmall (Nat.lt_of_not_ge h)).symm
  exact (congrArg (fun r => m*(n/m)+r) e).trans (splitCore hm n)


theorem evenModCF (n:Nat) : Even n ↔ n%2=0 := by
  constructor
  · rintro ⟨q,hq⟩
    have he:2*(n/2)+n%2=2*q+0:=(splitNat (Nat.succ_pos 1) n).trans (hq.trans ((Nat.two_mul q).symm.trans (Nat.add_zero _).symm))
    exact (splitUnique (Nat.mod_lt n (Nat.succ_pos 1)) (Nat.succ_pos 1) he).2
  · intro h
    have e:2*(n/2)+n%2=n:=splitNat (Nat.succ_pos 1) n
    exact ⟨n/2,e.symm.trans ((congrArg (2*(n/2)+·) h).trans (Nat.two_mul _))⟩
def evenDecCF (n:Nat) : Decidable (Even n) := decidable_of_iff (n%2=0) (evenModCF n).symm

theorem residueOneCF (n:Nat)(h:n%2≠0) : n%2=1 := by
  have hr:n%2<2:=Nat.mod_lt n (Nat.succ_pos 1)
  have hh : n%2≤1:=Nat.le_of_lt_succ hr
  cases e:n%2 with
  | zero=>exact False.elim (h e)
  | succ a=>have en:a=0:=Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ (Eq.mp (congrArg (fun t:Nat=>t≤1) e) hh));exact congrArg Nat.succ en

theorem modSuccEven (n:Nat)(h:n%2=0) : (n+1)%2=1 := by
  have e:2*(n/2)+n%2=n:=splitNat (Nat.succ_pos 1) n
  have en:n+1=2*(n/2)+1:=congrArg (·+1) (e.symm.trans (congrArg (2*(n/2)+·) h))
  exact (splitUnique (Nat.mod_lt (n+1) (Nat.succ_pos 1)) (Nat.lt_succ_self 1) ((splitNat (Nat.succ_pos 1) (n+1)).trans en)).2

theorem modSuccOdd (n:Nat)(h:n%2≠0) : (n+1)%2=0 := by
  have e:2*(n/2)+n%2=n:=splitNat (Nat.succ_pos 1) n
  have en:n+1=2*(n/2+1)+0 := by
    calc
      _=(2*(n/2)+1)+1:=congrArg (·+1) (e.symm.trans (congrArg (2*(n/2)+·) (residueOneCF n h)))
      _=2*(n/2)+2:=Nat.add_assoc _ _ _
      _=2*(n/2+1)+0:=(Nat.mul_succ 2 (n/2)).symm
  exact (splitUnique (Nat.mod_lt (n+1) (Nat.succ_pos 1)) (Nat.succ_pos 1) ((splitNat (Nat.succ_pos 1) (n+1)).trans en)).2

def rneg {R:Type u}[r:Ring R](x:R) : R := r.toAddCommGroup.toAddGroup.toSubNegMonoid.toNeg.neg x
theorem negativePowCF {R:Type u}[r:Ring R](n:Nat) : (rneg (1:R))^n=if n%2=0 then 1 else rneg 1 := by
  letI : Neg R := r.toAddCommGroup.toAddGroup.toSubNegMonoid.toNeg
  change (-1:R)^n=if n%2=0 then 1 else -1
  induction n with
  | zero=>exact (pow_zero _).trans (if_pos rfl).symm
  | succ n ih=>
    by_cases h:n%2=0
    · rw [pow_succ,ih,if_pos h,if_neg (fun e=>Nat.noConfusion ((modSuccEven n h).symm.trans e))]
      exact one_mul _
    · rw [pow_succ,ih,if_neg h,if_pos (modSuccOdd n h)]
      exact (neg_mul _ _).trans ((congrArg Neg.neg (one_mul (-1:R))).trans (neg_neg _))
theorem sumAlternatingModCF {R:Type u}[r:Ring R](m:Nat) : finiteSumCF (fun i:Fin m=>(rneg (1:R))^i.val)=if m%2=0 then 0 else 1 := by
  letI : Neg R := r.toAddCommGroup.toAddGroup.toSubNegMonoid.toNeg
  change finiteSumCF (fun i:Fin m=>(-1:R)^i.val)=if m%2=0 then 0 else 1
  induction m with
  | zero=>exact (exact_sum_univ_zero _).trans (if_pos rfl).symm
  | succ m ih=>
    have e:finiteSumCF (fun i:Fin (m+1)=>(-1:R)^i.val)=finiteSumCF (fun i:Fin m=>(-1:R)^i.val)+(-1:R)^m:=sumLast _
    have hp:(-1:R)^m=if m%2=0 then 1 else -1:=negativePowCF m
    rw [e,ih,hp]
    by_cases h:m%2=0
    · rw [if_pos h,if_pos h,if_neg (fun e=>Nat.noConfusion ((modSuccEven m h).symm.trans e))]
      exact zero_add _
    · rw [if_neg h,if_neg h,if_pos (modSuccOdd m h)]
      exact (add_comm _ _).trans (AddGroup.neg_add_cancel _)
theorem evenIteCF {R:Type u}(m:Nat)(z o:R) : @ite R (Even m) (evenDecCF m) z o=(if m%2=0 then z else o) := by
  by_cases h:m%2=0
  · exact (if_pos ((evenModCF m).mpr h)).trans (if_pos h).symm
  · exact (if_neg (fun e=>h ((evenModCF m).mp e))).trans (if_neg h).symm
theorem exact_sum_neg_one_pow (R:Type u)[Ring R](m:Nat) : finiteSumCF (fun i:Fin m=>(rneg (1:R))^i.val)=@ite R (Even m) (evenDecCF m) 0 1 := (sumAlternatingModCF m).trans (evenIteCF m 0 1).symm
end Peanlib.FinAltFold