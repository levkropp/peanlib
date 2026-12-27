import Probe
import Mathlib.Algebra.BigOperators.Fin
namespace Peanlib.CloudGodel
open Finset
abbrev listData (l:List Nat) (i:Fin l.length) : Nat := l[i]
theorem cpPair (l:List Nat) (x y:Fin l.length) (hxy:x≠y) : Nat.Coprime (coprimesCF (listData l) x) (coprimesCF (listData l) y) := by
  let a := listData l
  let s := coprimesCF a
  have h : ∀ x y:Fin l.length, x.val<y.val → Nat.Coprime (s x) (s y) := by
    intro x y xy
    change Nat.Coprime ((x.val+1)*Nat.factorial (supCF a)+1) ((y.val+1)*Nat.factorial (supCF a)+1)
    apply Nat.coprime_mul_succ
    apply Nat.dvd_factorial
    · omega
    · unfold supCF
      exact Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans (Nat.succ_le_of_lt y.isLt) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_succ _)))
  rcases lt_or_gt_of_ne hxy with hlt|hgt
  · exact h x y hlt
  · exact (h y x hgt).symm
noncomputable def crtList (l:List Nat) : {k:Nat // ∀ i:Fin l.length, Nat.ModEq (coprimesCF (listData l) i) k (listData l i)} := by
  let a := listData l
  let s := coprimesCF a
  have hs : ∀ i ∈ (Finset.univ : Finset (Fin l.length)), s i ≠ 0 := by intro i _; exact Nat.succ_ne_zero _
  have pp : Set.Pairwise (Finset.univ : Finset (Fin l.length)) (Function.onFun Nat.Coprime s) := by
    intro i _ j _ hij
    exact cpPair l i j hij
  let k := Nat.chineseRemainderOfFinset a s Finset.univ hs pp
  exact ⟨k,fun i=>k.property i (Finset.mem_univ i)⟩
theorem rawUnbeta (l:List Nat) : Nat.unbeta l = Nat.pair (crtList l).val (Nat.factorial (supCF (listData l))) := by
  unfold Nat.unbeta crtList
  rfl
theorem rawBeta (l:List Nat) (i:Fin l.length) : Nat.beta (Nat.unbeta l) i.val=(crtList l).val % coprimesCF (listData l) i := by
  rw [rawUnbeta]
  unfold Nat.beta coprimesCF
  rw [Nat.unpair_pair]
theorem crtBound (l:List Nat) : (crtList l).val < ∏ i:Fin l.length, coprimesCF (listData l) i := by
  unfold crtList
  exact Nat.chineseRemainderOfFinset_lt_prod _ _ _ _
theorem crtUnique (l:List Nat) (r w:Nat) (hr:r<∏ i:Fin l.length, coprimesCF (listData l) i) (hw:w<∏ i:Fin l.length, coprimesCF (listData l) i)
    (h : ∀ i:Fin l.length, Nat.ModEq (coprimesCF (listData l) i) r w) : r=w := by
  have co : (List.finRange l.length).Pairwise (Function.onFun Nat.Coprime (coprimesCF (listData l))) := by
    exact (List.nodup_finRange _).imp (fun h => cpPair l _ _ h)
  rw [Fin.prod_univ_def] at hr hw
  exact ((Nat.modEq_list_map_prod_iff co).mpr (fun i _=>h i)).eq_of_lt_of_lt hr hw
end Peanlib.CloudGodel
