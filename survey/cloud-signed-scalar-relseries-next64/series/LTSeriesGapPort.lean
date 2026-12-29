import RelSeriesIndexPort
import MonotoneResidual
namespace Peanlib.CloudLTSeriesGap
open Peanlib.MonotoneGap Peanlib.MonotoneResidual Peanlib.IntArchimedean
open Peanlib.IntOrderElim Peanlib.CheckedQuad.Difference
set_option maxHeartbeats 0

private theorem natAccum (p:LTSeries Nat) (i:Fin (p.length+1)) :
    ∀ k:Nat, ∀ hk:i.val+k<p.length+1, p.toFun i+k≤p.toFun ⟨i.val+k,hk⟩ := by
  intro k
  induction k with
  | zero =>
    intro hk
    have e : (⟨i.val+0,hk⟩ : Fin (p.length+1))=i := Fin.ext rfl
    rw [e,Nat.add_zero]
  | succ k ih =>
    intro hk
    have h0 : i.val+k<p.length := Nat.lt_of_succ_lt_succ hk
    let t : Fin p.length := ⟨i.val+k,h0⟩
    have hs := p.step t
    change p.toFun t.castSucc < p.toFun t.succ at hs
    have h1 := ih (Nat.lt_trans h0 (Nat.lt_succ_self _))
    change p.toFun i+k≤p.toFun t.castSucc at h1
    exact Nat.le_trans (Nat.succ_le_succ h1) hs

theorem natIndexGap (p:LTSeries Nat) (i j:Fin (p.length+1)) (hij:i≤j) :
    p.toFun i+j.val≤p.toFun j+i.val := by
  change i.val≤j.val at hij
  obtain ⟨k,e⟩ := natGapLE hij
  have hk:i.val+k<p.length+1 := e.symm ▸ j.isLt
  have h := natAccum p i k hk
  have eJ : (⟨i.val+k,hk⟩ : Fin (p.length+1))=j := Fin.ext e
  rw [eJ] at h
  calc
    p.toFun i+j.val = (p.toFun i+k)+i.val := by rw [←e,Nat.add_comm i.val k,←Nat.add_assoc]
    _ ≤ p.toFun j+i.val := Nat.add_le_add_right h _

private theorem cleanIntLeLt {x y z:Int} (h:Int.le x y) (k:Int.lt y z) : Int.lt x z := by
  have hk := (preorderCF.lt_iff_le_not_ge y z).mp k
  refine (preorderCF.lt_iff_le_not_ge x z).mpr ⟨preorderCF.le_trans x y z h hk.1,?_⟩
  intro h'
  exact hk.2 (preorderCF.le_trans z x y h' h)

private theorem intAccum (p:@LTSeries Int preorderCF) (i:Fin (p.length+1)) :
    ∀ k:Nat, ∀ hk:i.val+k<p.length+1,
      Int.le (p.toFun i+Int.ofNat k) (p.toFun ⟨i.val+k,hk⟩) := by
  intro k
  induction k with
  | zero =>
    intro hk
    have e : (⟨i.val+0,hk⟩ : Fin (p.length+1))=i := Fin.ext rfl
    rw [e]
    change Int.le (p.toFun i+0) (p.toFun i)
    rw [addZeroCF]
    exact preorderCF.le_refl _
  | succ k ih =>
    intro hk
    have h0 : i.val+k<p.length := Nat.lt_of_succ_lt_succ hk
    let t : Fin p.length := ⟨i.val+k,h0⟩
    have hs := p.step t
    change Int.lt (p.toFun t.castSucc) (p.toFun t.succ) at hs
    have h1 := ih (Nat.lt_trans h0 (Nat.lt_succ_self _))
    change Int.le (p.toFun i+Int.ofNat k) (p.toFun t.castSucc) at h1
    change Int.le (p.toFun i+Int.ofNat k.succ) (p.toFun t.succ)
    rw [addSuccCF]
    exact Int.add_one_le_of_lt (cleanIntLeLt h1 hs)

private theorem addNatPreserves (x y:Int) (h:Int.le x y) (k:Nat) :
    Int.le (x+Int.ofNat k) (y+Int.ofNat k) := by
  rw [addNatCF,addNatCF]
  apply (Peanlib.CheckedQuad.Difference.le _ _ _ _).mpr
  have hn := (intPairLE x y).mp h
  calc
    ((reprPair x).1+k)+(reprPair y).2 =
      ((reprPair x).1+(reprPair y).2)+k := Nat.add_right_comm _ _ _
    _ ≤ ((reprPair x).2+(reprPair y).1)+k := Nat.add_le_add_right hn _
    _ = (reprPair x).2+((reprPair y).1+k) := Nat.add_assoc _ _ _

private theorem addNatSwap (x:Int) (i k:Nat) :
    x+Int.ofNat (i+k)=(x+Int.ofNat k)+Int.ofNat i := by
  calc
    x+Int.ofNat (i+k) = value ((reprPair x).1+(i+k)) (reprPair x).2 := addNatCF x _
    _ = value (((reprPair x).1+k)+i) (reprPair x).2 := by
      rw [Nat.add_comm i k,←Nat.add_assoc]
    _ = value ((reprPair x).1+k) (reprPair x).2+Int.ofNat i := by
      rw [←pos i,←add,Nat.add_zero]
    _ = (x+Int.ofNat k)+Int.ofNat i := by rw [addNatCF x k]

theorem intIndexGap (p:@LTSeries Int preorderCF) (i j:Fin (p.length+1)) (hij:i≤j) :
    Int.le (p.toFun i+Int.ofNat j.val) (p.toFun j+Int.ofNat i.val) := by
  change i.val≤j.val at hij
  obtain ⟨k,e⟩ := natGapLE hij
  have hk:i.val+k<p.length+1 := e.symm ▸ j.isLt
  have h := intAccum p i k hk
  have eJ : (⟨i.val+k,hk⟩ : Fin (p.length+1))=j := Fin.ext e
  rw [eJ] at h
  have hs := addNatPreserves _ _ h i.val
  rw [← addNatSwap (p.toFun i) i.val k,e] at hs
  exact hs
end Peanlib.CloudLTSeriesGap
