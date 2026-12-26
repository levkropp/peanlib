import GRNNRatCoreSupport
namespace GaussianRat.GRNNRatCeilSupport
open GaussianRat.RatCoreBridge
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

abbrev FloorCert := ∀ n d q : Nat,
  ((d=0→q=0) ∧ (0<d→∃ r:Nat,r<d ∧ d*q+r=n)) → d=1 → q=n
def rceil (q : Rat) : Int := Int.neg (Rat.floor (rneg q))
def nceil (q : NNQ) : Nat := if nnnum q=0 then 0 else (nnnum q-1)/nnden q+1

theorem ceilRealize (cert : FloorCert) (q : NNQ) : rceil q.val=Int.ofNat (nceil q) := by
  let n := nnnum q
  let d := nnden q
  have hn : q.val.num = Int.ofNat n := (nnNumInt q).symm
  have hr : (rneg q.val).num = Int.neg (Int.ofNat n) := congrArg Int.neg hn
  change Int.neg (if d=1 then (rneg q.val).num else Int.ediv (rneg q.val).num (Int.ofNat d)) = Int.ofNat (if n=0 then 0 else (n-1)/d+1)
  rw [hr]
  cases en : n with
  | zero =>
    rw [if_pos rfl]
    split
    · rfl
    · cases ed : d with
      | zero => rfl
      | succ k =>
        have p : 0/(k+1)=0 := (GaussianRat.Compare.splitUnique (Nat.mod_lt 0 (Nat.succ_pos k)) (Nat.succ_pos k) ((GaussianRat.SubgraphSupport.splitNat (Nat.succ_pos k) 0).trans (Nat.mul_zero (k+1)).symm)).1
        change Int.neg (Int.ofNat (0/(k+1))) = Int.ofNat 0
        rw [p]
        rfl
  | succ k =>
    rw [if_neg ((fun e : k.succ=0 => Nat.noConfusion e))]
    split
    · rename_i h
      have e := cert k d (k/d) (GaussianRat.SubgraphSupport.divGraph k d) h
      change Int.ofNat k.succ = Int.ofNat (k/d+1)
      exact congrArg Int.ofNat (congrArg Nat.succ e).symm
    · cases ed : d with
      | zero =>
        have h : d ≠ 0 := q.val.den_nz
        exact False.elim (h ed)
      | succ j => rfl
end GaussianRat.GRNNRatCeilSupport
#print axioms GaussianRat.GRNNRatCeilSupport.rceil
#print axioms GaussianRat.GRNNRatCeilSupport.nceil
#print axioms GaussianRat.GRNNRatCeilSupport.ceilRealize

