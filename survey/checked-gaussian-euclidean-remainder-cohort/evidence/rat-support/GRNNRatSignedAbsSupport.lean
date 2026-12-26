import GRNNRatLiftSupport
import GRNNRatSignedNormalizeSupport
namespace GaussianRat.GRNNRatSignedAbsSupport
open GaussianRat.RatCoreBridge GaussianRat.RatOrderBridge GaussianRat.GRNNRatLiftSupport GaussianRat.RatSignedNormalizeBridge

abbrev AbsCert := ∀ n d : Nat, 0<d → n*d+n*d≤0 → n=0
def rabs (q : Rat) : Rat := rmax q (rneg q)
def iabs (z : Int) : Int := if z ≤ Int.neg z then Int.neg z else z

theorem negCoords (a : Int) : ipos (Int.neg a)=ineg a ∧ ineg (Int.neg a)=ipos a := by
  cases a with
  | ofNat n => cases n <;> exact ⟨rfl,rfl⟩
  | negSucc n => exact ⟨rfl,rfl⟩
theorem intAbsRealize (z : Int) : iabs z=Int.ofNat z.natAbs := by
  unfold iabs
  split
  · rename_i h
    cases z with
    | ofNat n =>
      cases n with
      | zero => rfl
      | succ k =>
        have t := (signedLe _ _).mp h
        change (k+1)+(k+1) ≤ 0+0 at t
        exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le (Nat.succ_pos _) (Nat.le_trans (Nat.le_add_right _ _) t)))
    | negSucc n => rfl
  · rename_i h
    cases z with
    | ofNat n => rfl
    | negSucc n => exact False.elim (h ((signedLe _ _).mpr (Nat.zero_le _)))

theorem absFields (cert : AbsCert) (q : Rat) : (rabs q).num=Int.ofNat q.num.natAbs ∧ (rabs q).den=q.den := by
  unfold rabs rmax
  have nh : (rneg q).num=Int.neg q.num := rfl
  have dh : (rneg q).den=q.den := rfl
  split
  · rename_i h
    refine ⟨?_,dh⟩
    rw [nh]
    cases en : q.num with
    | ofNat n =>
      have hh := (ratLeCross q (rneg q)).mp h
      unfold crossLeft crossRight at hh
      rw [nh,dh,en] at hh
      have nc := negCoords (Int.ofNat n)
      rw [nc.1,nc.2] at hh
      change n*q.den+n*q.den ≤ 0*q.den+0*q.den at hh
      rw [Nat.zero_mul] at hh
      have e := cert n q.den (denPos q) hh
      rw [e]; rfl
    | negSucc n => rfl
  · rename_i h
    refine ⟨?_,rfl⟩
    cases en : q.num with
    | ofNat n => rfl
    | negSucc n =>
      have hh : crossLeft q (rneg q) ≤ crossRight q (rneg q) := by
        unfold crossLeft crossRight
        rw [nh,dh,en]
        have nc := negCoords (Int.negSucc n)
        rw [nc.1,nc.2]
        change 0*q.den+0*q.den ≤ (n+1)*q.den+(n+1)*q.den
        rw [Nat.zero_mul]
        exact Nat.zero_le _
      exact False.elim (h ((ratLeCross _ _).mpr hh))
end GaussianRat.GRNNRatSignedAbsSupport
#print axioms GaussianRat.GRNNRatSignedAbsSupport.rabs
#print axioms GaussianRat.GRNNRatSignedAbsSupport.iabs
#print axioms GaussianRat.GRNNRatSignedAbsSupport.intAbsRealize
#print axioms GaussianRat.GRNNRatSignedAbsSupport.absFields
