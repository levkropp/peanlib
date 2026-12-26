import ExactDigitTelescope
import DigitInvListPAExact
namespace Peanlib.DigitTelescopeExact
open Peanlib.ScopeListSum
set_option maxHeartbeats 64000000

theorem lastMemCF (l:List Nat) (h:l≠[]) : l.getLast h∈l := by
  induction l with
  | nil=>exact False.elim (h rfl)
  | cons a l ih=>cases l with
    | nil=>exact .head []
    | cons b l=>
      have hn:(b::l)≠[]:=fun e=>Nat.noConfusion (congrArg List.length e)
      exact .tail a (ih hn)

theorem listDigitSumExact {p:Nat} (L:List Nat) {h_nonempty:L≠[]} (h_ne_zero:L.getLast h_nonempty≠0)
    (h_lt:∀ l∈L,l<p) :
    (p-1)*cleanRangeSum p (hornerNat p L) L.length=hornerNat p L-sumNat L := by
  have hp:1<p:=Nat.lt_of_le_of_lt (Nat.pos_of_ne_zero h_ne_zero) (h_lt _ (lastMemCF L h_nonempty))
  cases p with
  | zero=>exact False.elim (Nat.not_lt_zero _ hp)
  | succ p=>cases p with
    | zero=>exact False.elim (Nat.lt_irrefl 1 hp)
    | succ p=>
      let b:=p+2
      let n:=hornerNat b L
      have bp:0<b:=Nat.succ_pos _
      have e:cleanDigits b n=L:=DigitInvListPA.ScopeListSum.digits_exact_of_horner b hp L h_lt (fun _=>h_ne_zero)
      have tel:=telescope (p+1) n (Nat.succ_le_succ (Nat.zero_le p))
      have q:=qsumRangeCF b n bp (cleanDigits b n).length
      have hq:qsum b n (cleanDigits b n).length=cleanRangeSum b n L.length:=
        q.trans (congrArg (cleanRangeSum b n) (congrArg List.length e))
      have total:(p+1)*cleanRangeSum b n L.length+sumNat L=n :=
        (congrArg₂ Nat.add (congrArg ((p+1)*·) hq) (congrArg sumNat e)).symm.trans tel
      exact readSub ((Nat.add_comm _ _).trans total)
end Peanlib.DigitTelescopeExact
#print axioms Peanlib.DigitTelescopeExact.listDigitSumExact
