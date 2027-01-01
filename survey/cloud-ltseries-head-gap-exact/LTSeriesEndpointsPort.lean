import LTSeriesGapPort
namespace Peanlib.CloudLTSeriesEndpoints
open Peanlib.CloudLTSeriesGap Peanlib.IntArchimedean

theorem natHeadGap (p:LTSeries Nat) :
    p.toFun ⟨0,Nat.succ_pos p.length⟩+p.length≤p.last := by
  have h:=natIndexGap p ⟨0,Nat.succ_pos p.length⟩ (Fin.last p.length) (Nat.zero_le _)
  change p.toFun ⟨0,Nat.succ_pos p.length⟩+p.length≤p.last+0 at h
  exact h

theorem intHeadGap (p:@LTSeries Int preorderCF) :
    Int.le (p.toFun ⟨0,Nat.succ_pos p.length⟩+Int.ofNat p.length) p.last := by
  have h:=intIndexGap p ⟨0,Nat.succ_pos p.length⟩ (Fin.last p.length) (Nat.zero_le _)
  change Int.le (p.toFun ⟨0,Nat.succ_pos p.length⟩+Int.ofNat p.length) (p.last+0) at h
  rw [Peanlib.MonotoneGap.addZeroCF] at h
  exact h
end Peanlib.CloudLTSeriesEndpoints
#print axioms Peanlib.CloudLTSeriesEndpoints.natHeadGap
#print axioms Peanlib.CloudLTSeriesEndpoints.intHeadGap
