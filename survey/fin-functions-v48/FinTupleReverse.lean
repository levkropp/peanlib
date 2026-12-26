import FinTupleCons
import FinTupleInsert
namespace Peanlib.FinTupleReverse
open Peanlib.FinTableBase
open Peanlib.FinTupleIndex
open Peanlib.FinTupleCons
open Peanlib.FinTupleInsert
theorem consReverse (cert:Cert) {α:Sort u} {n:Nat} (a:α) (f:Fin n→α) (i:Fin (n+1)) :
    @consCF n (fun _=>α) a f i.rev=@Fin.snoc n (fun _=>α) (f∘Fin.rev) a i := by
  by_cases h:i.val<n
  · let j:Fin n := ⟨i.val,h⟩
    have ei : i=j.castSucc := Fin.eq_of_val_eq rfl
    have h1 : (i.val+1)+i.rev.val=1+n := (addSub (Nat.succ_le_of_lt i.isLt)).trans (Nat.add_comm n 1)
    have h2 : (i.val+1)+j.rev.val=n := addSub (Nat.succ_le_of_lt h)
    have er : i.rev=j.rev.succ := Fin.eq_of_val_eq ((revLeft cert 1 n i.val i.rev.val j.rev.val h1 h2).trans (Nat.add_comm 1 j.rev.val))
    rw [er,ei,consSucc cert,snocCastSucc cert]
    rfl
  · have ge := notLt cert i.val n (fun hh=>h ((nLtIff _ _).mp hh))
    have e : i.val=n := lastIndex cert n i.val ge ((nLtIff _ _).mpr i.isLt)
    have ei : i=Fin.last n := Fin.eq_of_val_eq e
    have er : i.rev=zeroAt n := Fin.eq_of_val_eq (show n+1-(i.val+1)=0 from subZero (Nat.le_of_eq (congrArg (fun z=>z+1) e.symm)))
    rw [er,ei,consZero cert,snocLast cert]
theorem snocReverse (cert:Cert) {α:Sort u} {n:Nat} (a:α) (f:Fin n→α) (i:Fin (n+1)) :
    @Fin.snoc n (fun _=>α) f a i.rev=@consCF n (fun _=>α) a (f∘Fin.rev) i := by
  by_cases h:i.val=0
  · have ei : i=zeroAt n := Fin.eq_of_val_eq h
    have er : i.rev=Fin.last n := Fin.eq_of_val_eq (show n+1-(i.val+1)=n from by
      rw [h]
      have es : (n+1)-1=(1+n)-1 := congrArg (fun z=>z-1) (Nat.add_comm n 1)
      exact es.trans (offset cert 1 n ((1+n)-1) (subCode 1 (1+n))))
    rw [er,ei,snocLast cert,consZero cert]
  · have hp := Nat.pos_of_ne_zero h
    let j : Fin n := ⟨i.val-1,predBoundNat hp i.isLt⟩
    have sum : 1+j.val=i.val := (Nat.add_comm 1 j.val).trans (predSplit hp)
    have ei : i=j.succ := Fin.eq_of_val_eq (predSplit hp).symm
    have h1 : (i.val+1)+i.rev.val=n+1 := addSub (Nat.succ_le_of_lt i.isLt)
    have h2 : (j.val+1)+j.rev.val=n := addSub (Nat.succ_le_of_lt j.isLt)
    have er : i.rev=j.rev.castSucc := Fin.eq_of_val_eq (revRight cert n 1 i.val j.val i.rev.val j.rev.val sum h1 h2)
    rw [er,ei,snocCastSucc cert,consSucc cert]
    rfl
end Peanlib.FinTupleReverse
#print axioms Peanlib.FinTupleReverse.consReverse
#print axioms Peanlib.FinTupleReverse.snocReverse

