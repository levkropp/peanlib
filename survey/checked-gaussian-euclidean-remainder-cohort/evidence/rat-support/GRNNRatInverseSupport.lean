import GRNNRatCoreSupport
namespace GaussianRat.GRNNRatInverseSupport
open GaussianRat.RatCoreBridge
set_option linter.deprecated false

theorem nonnegNatNum (q : Rat) (n : Nat) (e : q.num = Int.ofNat n) : rle rzero q := by
  change q.blt rzero = false
  unfold Rat.blt
  rw [e]
  change (if (decide (Int.ofNat n < 0) && decide ((0 : Int) ≤ 0)) = true then true else if Int.ofNat n = 0 then decide ((0 : Int) < 0) else if (decide (0 < Int.ofNat n) && decide ((0 : Int) ≤ 0)) = true then false else decide (Int.ofNat n * (1 : Int) < 0 * (Int.ofNat q.den))) = false
  rw [decide_eq_false (intNatNotNeg n)]
  cases n with
  | zero => rfl
  | succ n =>
    rw [decide_eq_true (intNatPos n)]
    rfl

theorem rinvNN (q : NNQ) : rle rzero (rinv q.val) := by
  unfold rinv
  split
  · rename_i h
    exact False.elim (intNatNotNeg (nnnum q) ((nnNumInt q).symm ▸ h))
  · split
    · exact nonnegNatNum _ (nnden q) rfl
    · exact q.property

def nninv (q : NNQ) : NNQ := ⟨rinv q.val,rinvNN q⟩

theorem nnInvGraph (q : NNQ) :
    (nnnum q=0 → nnnum (nninv q)=0 ∧ nnden (nninv q)=nnden q) ∧
    (nnnum q≠0 → nnnum (nninv q)=nnden q ∧ nnden (nninv q)=nnnum q) := by
  change (nnnum q=0 → (rinv q.val).num.natAbs=0 ∧ (rinv q.val).den=q.val.den) ∧
    (nnnum q≠0 → (rinv q.val).num.natAbs=q.val.den ∧ (rinv q.val).den=nnnum q)
  unfold rinv
  split
  · rename_i h
    exact False.elim (intNatNotNeg (nnnum q) ((nnNumInt q).symm ▸ h))
  · split
    · rename_i h
      exact ⟨fun e => False.elim (posNumNeZero h ((nnNumInt q).symm.trans (congrArg Int.ofNat e))),fun _ => ⟨rfl,rfl⟩⟩
    · rename_i hn hp
      constructor
      · intro h; exact ⟨h,rfl⟩
      · intro h
        cases e : nnnum q with
        | zero => exact False.elim (h e)
        | succ n =>
          have k := intNatPos n
          exact False.elim (hp ((congrArg Int.ofNat e).symm.trans (nnNumInt q) ▸ k))
end GaussianRat.GRNNRatInverseSupport
#print axioms GaussianRat.GRNNRatInverseSupport.nonnegNatNum
#print axioms GaussianRat.GRNNRatInverseSupport.rinvNN
#print axioms GaussianRat.GRNNRatInverseSupport.nninv
#print axioms GaussianRat.GRNNRatInverseSupport.nnInvGraph
