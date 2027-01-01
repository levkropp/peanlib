import ZModUniversalCast
namespace Peanlib.CloudZModCastPred
open Peanlib.CloudZModUniversalCast Peanlib.CloudNatCastMapPrime Peanlib.CloudIntCastArithmetic Peanlib.Compare
universe u
theorem modSmallCF {m a:Nat} (ha:a<m) : a%m=a := by
  have hm:=Nat.lt_of_le_of_lt (Nat.zero_le a) ha
  have he: m*(a/m)+a%m = m*0+a := (splitNat hm a).trans (by rw [Nat.mul_zero,Nat.zero_add])
  exact (splitUnique (Nat.mod_lt a hm) ha he).2
theorem castNegOneCF {R:Type u} [Ring R] (n:Nat) :
    (zcastC n (zNeg n (zOne n)):R)= (n:R)-1 := by
  cases n with
  | zero =>
    change ((Int.negSucc 0:Int):R)=(0:Nat)-1
    rw [negSuccCF,Nat.cast_zero,Nat.cast_one,zero_sub]
  | succ n =>
    cases n with
    | zero =>
      change ((0:Nat):R)=(1:Nat)-1
      rw [Nat.cast_zero,Nat.cast_one,sub_eq_add_neg,add_neg_cancel]
    | succ n =>
      change ((((n.succ.succ - 1%n.succ.succ)%n.succ.succ:Nat):R))=(n.succ.succ:R)-1
      have h:1<n.succ.succ := Nat.succ_lt_succ (Nat.succ_pos n)
      rw [modSmallCF h]
      have h2:n.succ.succ-1<n.succ.succ := Nat.succ_lt_succ (Nat.lt_succ_self n)
      rw [modSmallCF h2,nSub (Nat.le_of_lt h),Nat.cast_one]
def zZero (n:Nat) : ZMod n := Nat.casesOn n (Int.ofNat 0) (fun m=>⟨0,Nat.succ_pos m⟩)
theorem castSubOneCF {R:Type u} [Ring R] {n:Nat} (k:ZMod n) :
    (zcastC n (zSub n k (zOne n)):R) = (if k=zZero n then (n:R) else zcastC n k)-1 := by
  by_cases hk:k=zZero n
  · subst k
    rw [if_pos rfl]
    have h : zSub n (zZero n) (zOne n)=zNeg n (zOne n) := by
      cases n with
      | zero=>rfl
      | succ n=>rfl
    rw [h,castNegOneCF n]
  · rw [if_neg hk]
    cases n with
    | zero =>
      change (Int.cast (Int.sub k (Int.ofNat 1)):R)=(Int.cast k:R)-1
      exact (iSub (R:=R) k (Int.ofNat 1)).trans (congrArg (fun x:R => (Int.cast k:R)-x) ((ofNatCF (R:=R) 1).trans Nat.cast_one))
    | succ n =>
      have ha : 0<k.val := Nat.pos_of_ne_zero (fun e=>hk (Fin.ext e))
      have h1 : 1<n.succ := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt ha) k.isLt
      have h2 : k.val-1<n.succ := Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt
      change ((((n.succ-(1%n.succ)+k.val)%n.succ:Nat):R))=(k.val:R)-1
      rw [modSmallCF h1]
      have he : n.succ-1+k.val=n.succ*1+(k.val-1) := by
        cases hv:k.val with
        | zero=>exact False.elim (Nat.not_lt_zero _ (hv ▸ ha))
        | succ v =>
          rw [Nat.mul_one,Nat.succ_sub_one,Nat.succ_sub_one,Nat.add_succ,Nat.succ_add]
      have hs:=splitNat (Nat.succ_pos n) (n.succ-1+k.val)
      have hm := (splitUnique (Nat.mod_lt _ (Nat.succ_pos n)) h2 (hs.trans he)).2
      rw [hm,nSub (Nat.succ_le_of_lt ha),Nat.cast_one]
end Peanlib.CloudZModCastPred
#print axioms Peanlib.CloudZModCastPred.castNegOneCF
#print axioms Peanlib.CloudZModCastPred.castSubOneCF
