import Mathlib.Algebra.BigOperators.Fin
import MatrixSupport
import ReflectionSupport
import FinBigOps
import FinAltFold
open Peanlib.FinTupleCons Peanlib.ScopeListSum Peanlib.MatrixDotFinite Peanlib.MatrixReflectionFinite Peanlib.FinBigOps Peanlib.FinAltFold
namespace Peanlib.FinAltTelescope
universe u
abbrev subNegCF {A:Type u}[AddCommGroup A] : SubNegMonoid A := (inferInstance:AddCommGroup A).toAddGroup.toSubNegMonoid
local instance (priority:=10000) cleanGroupZero (A:Type u)[AddCommGroup A] : Zero A := (subNegCF (A:=A)).toAddMonoid.toAddZeroClass.toZero
local instance (priority:=10000) cleanGroupNeg (A:Type u)[AddCommGroup A] : Neg A := (subNegCF (A:=A)).toNeg
def gNeg {A:Type u}[AddCommGroup A](x:A) : A := @Neg.neg A (subNegCF (A:=A)).toNeg x
def actCF {A:Type u}[AddCommGroup A](n:Int)(x:A) : A := @ZSMul.zsmul A (subNegCF (A:=A)).toZSMul n x
theorem actOneCF {A:Type u}[AddCommGroup A](x:A) : actCF 1 x=x := @one_zsmul A subNegCF x
theorem actNegOneCF {A:Type u}[AddCommGroup A](x:A) : actCF (Int.negSucc 0) x=gNeg x := @neg_one_zsmul A subNegCF x

theorem signPowCF (i:Nat) : Int.pow (Int.negSucc 0) i=(if i%2=0 then Int.ofNat 1 else Int.negSucc 0) := by
  change (if i%2=0 then Int.ofNat (Nat.pow 1 i) else Int.neg (Int.ofNat (Nat.pow 1 i)))=_
  have hp : Nat.pow 1 i=1 := Nat.one_pow i
  rw [hp]
  by_cases h:i%2=0
  · rw [if_pos h,if_pos h] <;> rfl
  · rw [if_neg h,if_neg h] <;> rfl

def altAct {A:Type u}[AddCommGroup A](i:Nat)(x:A) : A := actCF (Int.pow (Int.negSucc 0) i) x
theorem altActParity {A:Type u}[AddCommGroup A](i:Nat)(x:A) : altAct i x=if i%2=0 then x else gNeg x := by
  unfold altAct
  rw [signPowCF]
  by_cases h:i%2=0
  · rw [if_pos h,if_pos h];exact actOneCF x
  · rw [if_neg h,if_neg h];exact actNegOneCF x
theorem altActZero {A:Type u}[AddCommGroup A](x:A) : altAct 0 x=x := (altActParity 0 x).trans (if_pos rfl)
theorem altActStep {A:Type u}[AddCommGroup A](i:Nat)(x:A) : altAct (i+1) x=gNeg (altAct i x) := by
  rw [altActParity,altActParity]
  by_cases h:i%2=0
  · rw [if_pos h,if_neg (fun e=>Nat.noConfusion ((modSuccEven i h).symm.trans e))]
  · rw [if_neg h,if_pos (modSuccOdd i h)];exact (neg_neg x).symm
theorem altActAdd {A:Type u}[AddCommGroup A](i:Nat)(x y:A) : altAct i (x+y)=altAct i x+altAct i y := by
  rw [altActParity,altActParity,altActParity]
  by_cases h:i%2=0
  · rw [if_pos h,if_pos h,if_pos h]
  · rw [if_neg h,if_neg h,if_neg h]
    change -(x+y)=(-x)+(-y)
    exact (neg_add_rev _ _).trans (add_comm _ _)
theorem actCancelStep {A:Type u}[AddCommGroup A](i:Nat)(x:A) : altAct i x+altAct (i+1) x=0 :=
  (congrArg (altAct i x+·) (altActStep i x)).trans ((add_comm _ _).trans (AddGroup.neg_add_cancel _))

theorem telescopeCore {A:Type u}[AddCommGroup A](n:Nat)(d r:Fin (n+1)→A)(h0:d (zeroAt n)=r (zeroAt n))(hm:∀ i:Fin n,d i.succ=r i.castSucc+r i.succ) : finiteSumCF (fun i=>altAct i.val (d i))=altAct n (r (Fin.last n)) := by
  induction n with
  | zero=>exact (exact_sum_univ_one _).trans (congrArg (altAct 0) h0)
  | succ n ih=>
    let dp:Fin (n+1)→A:=fun i=>d i.castSucc
    let rp:Fin (n+1)→A:=fun i=>r i.castSucc
    have hdp:dp (zeroAt n)=rp (zeroAt n):=h0
    have hmp:∀ i:Fin n,dp i.succ=rp i.castSucc+rp i.succ := fun i=>hm i.castSucc
    have h:=ih dp rp hdp hmp
    have el: d (Fin.last (n+1))=r (Fin.last n).castSucc+r (Fin.last (n+1)):=hm (Fin.last n)
    calc
      _=finiteSumCF (fun i:Fin (n+1)=>altAct i.val (dp i))+altAct (n+1) (d (Fin.last (n+1))) := sumLast _
      _=altAct n (r (Fin.last n).castSucc)+altAct (n+1) (r (Fin.last n).castSucc+r (Fin.last (n+1))) := congr2 (·+·) h (congrArg (altAct (n+1)) el)
      _=altAct n (r (Fin.last n).castSucc)+(altAct (n+1) (r (Fin.last n).castSucc)+altAct (n+1) (r (Fin.last (n+1)))) := congrArg (_+·) (altActAdd _ _ _)
      _=(altAct n (r (Fin.last n).castSucc)+altAct (n+1) (r (Fin.last n).castSucc))+altAct (n+1) (r (Fin.last (n+1))) := (add_assoc _ _ _).symm
      _=_ := (congrArg (·+altAct (n+1) (r (Fin.last (n+1)))) (actCancelStep _ _)).trans (zero_add _)

theorem exact_sum_neg_one_pow_eq_zero {A:Type u}[AddCommGroup A]{n:Nat}(d:Fin (n+2)→A)(r:Fin (n+1)→A)
    (h_first:d (zeroAt (n+1))=r (zeroAt n)) (h_mid:∀i:Fin n,d i.succ.castSucc=r i.castSucc+r i.succ) (h_last:d (Fin.last (n+1))=r (Fin.last n)) : finiteSumCF (fun i=>altAct i.val (d i))=0 := by
  have hp:=telescopeCore n (fun i:Fin (n+1)=>d i.castSucc) r h_first h_mid
  exact (sumLast (fun i:Fin (n+2)=>altAct i.val (d i))).trans ((congr2 (·+·) hp (congrArg (altAct (n+1)) h_last)).trans (actCancelStep n (r (Fin.last n))))
end Peanlib.FinAltTelescope