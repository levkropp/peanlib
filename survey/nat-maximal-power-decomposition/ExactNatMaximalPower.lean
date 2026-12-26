import SignedRootProof
import JointTotalRootReplay
import Mathlib.Data.Nat.Factorization.Basic
namespace RootExtract.MaximalPower
open RootExtract.ValuationView RootExtract.Compare
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
theorem actualJointPA (p n : Nat) (hp:1<p) (hn:n≠0) :
    ¬p∣divMaxPow n p ∧ Nat.pow p (RootExtract.ValuationView.padicValNat p n)*divMaxPow n p=n := by
  have paTotal : nEx (fun e=>nEx (fun q=>nJoint p n e q)) := JointTotalRootReplay.exportedNegative p n
  have actual e q (j:nJoint p n e q) : PlainJoint p n e q :=
    (nJointIff Peanlib.ENatPowChecked.power_total.exportedNegative p n e q).mp j
  have same e q (j:nJoint p n e q) : e=RootExtract.ValuationView.padicValNat p n ∧ q=divMaxPow n p :=
    sameJoint (actual e q j) (wholeSpec p n)
  constructor
  · intro h
    apply paTotal
    intro e hE
    apply hE
    intro q jq
    exact (actual e q jq).2.2.2 hp hn (Eq.mpr (congrArg (fun v=>p∣v) (same e q jq).2) h)
  · apply Decidable.byContradiction
    intro reject
    apply paTotal
    intro e hE
    apply hE
    intro q jq
    have E := same e q jq
    exact reject (Eq.mp (congrArg₂ (fun t v=> Nat.pow p t*v=n) E.1 E.2) (actual e q jq).2.2.1)
theorem maximalPowerExact : ∀ {n:Nat}, n≠0 → ∀ p:Nat, p≠1 → ∃ e q:Nat, ¬p∣q ∧ n=Nat.pow p e*q := by
  intro n hn p hp
  cases p with
  | zero=>
    refine ⟨0,n,?_,(Nat.one_mul n).symm⟩
    intro d
    obtain ⟨q,hq⟩ := d
    exact hn (hq.trans (Nat.zero_mul _))
  | succ p =>
    cases p with
    | zero=>exact False.elim (hp rfl)
    | succ p=>
      have h:=actualJointPA p.succ.succ n (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le p))) hn
      exact ⟨RootExtract.ValuationView.padicValNat p.succ.succ n,divMaxPow n p.succ.succ,h.1,h.2.symm⟩
theorem oddFromNotTwoDvd (n:Nat) (h:¬2∣n) : ∃ m:Nat,n=2*m+1 := by
  have nz : n%2≠0 := fun e=>h ((dvdMod 2 n).mpr e)
  have lt : n%2<2 := Nat.mod_lt _ (Nat.succ_pos 1)
  have r : n%2=1 := by
    cases e:n%2 with
    | zero=>exact False.elim (nz e)
    | succ t=>
      cases t with
      | zero=>rfl
      | succ t=>
        have H: t.succ.succ<2 := Eq.mp (congrArg (fun a=>a<2) e) lt
        exact False.elim (Nat.not_lt_zero _ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ H)))
  have e:=splitNat (Nat.succ_pos 1) n
  rw [r] at e
  exact ⟨n/2,e.symm⟩
theorem oddPowerExact : ∀ {n:Nat}, n≠0 → ∃ k m:Nat, (∃ t:Nat,m=2*t+1) ∧ n=Nat.pow 2 k*m := by
  intro n hn
  obtain ⟨k,m,h,e⟩:=maximalPowerExact hn 2 (by decide)
  exact ⟨k,m,oddFromNotTwoDvd m h,e⟩
end RootExtract.MaximalPower
#print axioms RootExtract.MaximalPower.maximalPowerExact
#print axioms RootExtract.MaximalPower.oddPowerExact
