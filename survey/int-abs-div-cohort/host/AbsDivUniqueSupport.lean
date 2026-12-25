import IntDivExtSupport
import AbsDvdSupport
namespace Peanlib.SignedMagnitude
open Peanlib.SignedEncoding Peanlib.SignedDiv Peanlib.SignedCongr

def SplitCert : Prop :=
  ∀ m a b r s:Nat, (¬∀ w:Nat,r.succ+w=m→False) →
  (¬∀ w:Nat,s.succ+w=m→False) → splitNeg m a b r s

theorem candidateUniqueCF (H:SplitCert) {x n q r:Int} (hn:n≠0)
    (hd:r+n*q=x) (hr:0≤r) (hu:r<(n.natAbs:Int)) :
    x/n=q ∧ x%n=r := by
  cases r with
  | negSucc r => cases hr
  | ofNat r =>
    obtain ⟨s,es,hs,_⟩ := remRep x n (nonzeroMagnitude n hn)
    let u:=positiveQuotCode n q
    let v:=positiveQuotCode n (x/n)
    have A : decode (rawAdd (natCode r) (rawMul (natCode n.natAbs) u))=x :=
      (add_correct _ _ (natCode_correct r) (positiveQuotProd n q)).trans hd
    have B : decode (rawAdd (natCode s) (rawMul (natCode n.natAbs) v))=x :=
      (add_correct _ _ ((natCode_correct s).trans es.symm) (positiveQuotProd n (x/n))).trans (edivDecompose x n).symm
    have D:= (balancedDecode n.natAbs r s u v).mp (A.trans B.symm)
    have E:= (recoverSplit n.natAbs (u.pos+v.neg) (u.neg+v.pos) r s).mp
      (H _ _ _ _ _ ((negLeIff _ _).mpr (intNatLt.mp hu)) ((negLeIff _ _).mpr hs))
    exact ⟨((positiveQuotCodeEq n q (x/n)).mp (E.mp D).1).symm,
      es.trans (congrArg Int.ofNat (E.mp D).2).symm⟩

theorem divisorAbsRemCF (H:SplitCert) (a n:Int) : a%iabs n=a%n := by
  have hm:(iabs n).natAbs=n.natAbs := (congrArg Int.natAbs (iabsMagnitude n)).trans (show (Int.ofNat n.natAbs).natAbs=n.natAbs from rfl)
  by_cases h:n.natAbs=0
  · exact (remZero a (iabs n) (hm.trans h)).trans (remZero a n h).symm
  · have hn:0<n.natAbs:=Nat.pos_of_ne_zero h
    obtain ⟨r,er,hr,ar⟩:=remRep a (iabs n) (hm.symm ▸ hn)
    obtain ⟨s,es,hs,as⟩:=remRep a n hn
    rw [hm] at hr ar
    obtain ⟨u,v,e⟩ := natCongrTrans _ _ _ _ (natCongrSymm _ _ _ ar) as
    change (r+0)+n.natAbs*v=(0+s)+n.natAbs*u at e
    rw [Nat.add_zero,Nat.zero_add,Nat.add_comm r,Nat.add_comm s] at e
    have S:=(recoverSplit n.natAbs v u r s).mp (H _ _ _ _ _ ((negLeIff _ _).mpr hr) ((negLeIff _ _).mpr hs))
    exact er.trans ((congrArg Int.ofNat (S.mp e).2).trans es.symm)
end Peanlib.SignedMagnitude
#print axioms Peanlib.SignedMagnitude.candidateUniqueCF
#print axioms Peanlib.SignedMagnitude.divisorAbsRemCF
