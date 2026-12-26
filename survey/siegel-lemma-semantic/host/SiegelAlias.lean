import SiegelEquiv
namespace Peanlib.SiegelAlias
open Peanlib.SiegelNative Peanlib.SiegelGraph Matrix Finset
attribute [local instance] Matrix.seminormedAddCommGroup
set_option maxHeartbeats 64000000
universe u v
abbrev RawPrimeSource : Prop := ∀ {α : Type u} {β : Type v} [Fintype α] [Fintype β]
  (A : Matrix α β Int) (hn : Fintype.card α < Fintype.card β) (hm : 0 < Fintype.card α) (hA : A≠0),
  ∃ t : β → Int, t≠0 ∧ A.mulVec t=0 ∧
    ‖t‖ ≤ ((Fintype.card β : Real)*‖A‖)^((Fintype.card α:Real)/((Fintype.card β:Real)-Fintype.card α))

theorem normOneLe {α : Type u} {β : Type v} [Fintype α] [Fintype β] (A : Matrix α β Int) (hne : A≠0) : 1≤‖A‖ := by
  classical
  have q : ∃ i j, A i j ≠ 0 := by
    by_contra h
    apply hne
    ext i j
    exact not_not.mp (fun e=>h ⟨i,j,e⟩)
  obtain ⟨i,j,h⟩ := q
  have q' : 1≤(A i j).natAbs := by omega
  have q'' : (1:Real)≤((A i j).natAbs:Real) := by exact_mod_cast q'
  exact le_trans q'' (intNorm (A i j) ▸ Matrix.norm_entry_le_entrywise_sup_norm A)

theorem rawToPrime (h : RawSource.{u,v}) : RawPrimeSource.{u,v} := by
  intro α β instα instβ A hn hm hA
  obtain ⟨t,ht,hz,hb⟩ := h A hn hm
  rw [max_eq_right (normOneLe A hA)] at hb
  exact ⟨t,ht,hz,hb⟩

theorem primeToRaw (h : RawPrimeSource.{u,v}) : RawSource.{u,v} := by
  classical
  intro α β instα instβ A hn hm
  by_cases hA : A=0
  · let t : β→Int := fun _=>1
    have ht : t≠0 := by
      intro hzero
      have hn' : 0<Fintype.card β := by omega
      let j := Classical.choice (Fintype.card_pos_iff.mp hn')
      have q := congrFun hzero j
      change (1:Int)=0 at q
      omega
    have hz : A.mulVec t=0 := by rw [hA,Matrix.zero_mulVec]
    have hb : ‖t‖ ≤ 1 := (vecNormBound t 1 (by norm_num)).mpr (by intro j; norm_num [t])
    have hn' : (1:Real)≤(Fintype.card β:Real) := by exact_mod_cast (show 1≤Fintype.card β by omega)
    have he : 0≤(Fintype.card α:Real)/((Fintype.card β:Real)-Fintype.card α) := by
      apply div_nonneg (by positivity)
      have hn'' : (Fintype.card α:Real)≤Fintype.card β := by exact_mod_cast hn.le
      exact sub_nonneg.mpr hn''
    have rbound : (1:Real)≤((Fintype.card β:Real)*max 1 ‖A‖)^((Fintype.card α:Real)/((Fintype.card β:Real)-Fintype.card α)) := by
      apply Real.one_le_rpow _ he
      exact one_le_mul_of_one_le_of_one_le hn' (le_max_left ..)
    exact ⟨t,ht,hz,le_trans hb rbound⟩
  · obtain ⟨t,ht,hz,hb⟩ := h A hn hm hA
    rw [max_eq_right (normOneLe A hA)]
    exact ⟨t,ht,hz,hb⟩
end Peanlib.SiegelAlias
#print axioms Peanlib.SiegelAlias.rawToPrime
#print axioms Peanlib.SiegelAlias.primeToRaw
