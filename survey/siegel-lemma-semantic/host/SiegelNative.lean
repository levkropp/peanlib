import Mathlib.NumberTheory.SiegelsLemma
import Mathlib.Tactic
namespace Peanlib.SiegelNative
open Matrix Finset
attribute [local instance] Matrix.seminormedAddCommGroup
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
universe u v
abbrev RawSource : Prop := ∀ {α : Type u} {β : Type v} [Fintype α] [Fintype β]
  (A : Matrix α β Int) (hn : Fintype.card α < Fintype.card β) (hm : 0 < Fintype.card α),
  ∃ t : β → Int, t ≠ 0 ∧ A.mulVec t = 0 ∧
    ‖t‖ ≤ ((Fintype.card β : Real) * max 1 ‖A‖) ^
      ((Fintype.card α : Real) / ((Fintype.card β : Real) - Fintype.card α))

abbrev NativeBound : Prop := ∀ (m n H : Nat), 0 < m → m < n → 1 ≤ H →
  ∀ (A : Matrix (Fin m) (Fin n) Int), (∀ i j, (A i j).natAbs ≤ H) →
    ∃ t : Fin n → Int, t ≠ 0 ∧ A.mulVec t = 0 ∧
      ∀ j, (t j).natAbs ^ (n-m) ≤ (n*H)^m

theorem intNorm (a : Int) : ‖a‖ = (a.natAbs : Real) := by
  rw [Int.norm_eq_abs, ← Int.cast_abs, ← Int.natCast_natAbs]
  simp

theorem vecNormBound {β : Type v} [Fintype β] (t : β → Int) (R : Real) (hR : 0 ≤ R) :
    ‖t‖ ≤ R ↔ ∀ j, ((t j).natAbs : Real) ≤ R := by
  rw [← Matrix.norm_replicateCol (ι := Unit) t, Matrix.norm_le_iff hR]
  constructor
  · intro h j
    rw [← intNorm]
    exact h j ()
  · intro h j k
    rw [Matrix.replicateCol_apply, intNorm]
    exact h j

def maxMagnitude {α : Type u} {β : Type v} [Fintype α] [Fintype β] (A : Matrix α β Int) : Nat :=
  Finset.univ.sup (fun p : α × β => (A p.1 p.2).natAbs)

theorem magnitudeLe {α : Type u} {β : Type v} [Fintype α] [Fintype β] (A : Matrix α β Int) (i : α) (j : β) :
    (A i j).natAbs ≤ maxMagnitude A := Finset.le_sup (s := Finset.univ) (f := fun p : α × β => (A p.1 p.2).natAbs) (b := (i,j)) (Finset.mem_univ _)

theorem normMagnitude {α : Type u} {β : Type v} [Fintype α] [Fintype β] (A : Matrix α β Int) :
    ‖A‖ = (maxMagnitude A : Real) := by
  classical
  apply le_antisymm
  · apply (Matrix.norm_le_iff (by positivity)).mpr
    intro i j
    rw [intNorm]
    exact_mod_cast magnitudeLe A i j
  · have aux : ∀ (s : Finset (α × β)), ((s.sup (fun p => (A p.1 p.2).natAbs) : Nat) : Real) ≤ ‖A‖ := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using norm_nonneg A
      | insert p s hp ih =>
        rw [Finset.sup_insert]
        change ((max (A p.1 p.2).natAbs (s.sup (fun p => (A p.1 p.2).natAbs)) : Nat) : Real) ≤ ‖A‖
        rw [Nat.cast_max]
        refine max_le ?_ ih
        rw [← intNorm]
        exact Matrix.norm_entry_le_entrywise_sup_norm A
    exact aux _

theorem rootPowerIff (m n H a : Nat) (hm : 0 < m) (hn : m < n) :
    ((a : Real) ≤ ((n*H : Nat) : Real) ^ ((m : Real) / ((n : Real) - m))) ↔
      a^(n-m) ≤ (n*H)^m := by
  have hd : 0 < (n-m : Nat) := Nat.sub_pos_of_lt hn
  have hdR : 0 < ((n-m : Nat) : Real) := by exact_mod_cast hd
  have hnR : (m : Real) < n := by exact_mod_cast hn
  have he : 0 ≤ ((m : Real) / ((n : Real)-m)) := div_nonneg (by positivity) (sub_nonneg.mpr hnR.le)
  have hr : 0 ≤ (((n*H : Nat) : Real) ^ ((m : Real) / ((n : Real)-m))) := Real.rpow_nonneg (by positivity) _
  have cancel : (m : Real) / ((n : Real)-m) * ((n-m : Nat):Real) = (m:Real) := by
    rw [Nat.cast_sub hn.le]
    field_simp [ne_of_gt (sub_pos.mpr hnR)]
  rw [← Real.rpow_le_rpow_iff (by positivity : 0 ≤ (a:Real)) hr hdR, ← Real.rpow_mul (by positivity : 0 ≤ ((n*H:Nat):Real)), cancel]
  simp only [Real.rpow_natCast]
  exact_mod_cast Iff.rfl

-- Reindexing is fully polymorphic at the boundary; no finite carrier is specialized.
theorem nativeToRaw (h : NativeBound) : RawSource.{u,v} := by
  classical
  intro α β instα instβ A hn hm
  let e := Fintype.equivFin α
  let f := Fintype.equivFin β
  let m := Fintype.card α
  let n := Fintype.card β
  let H := max 1 (maxMagnitude A)
  let M : Matrix (Fin m) (Fin n) Int := fun i j => A (e.symm i) (f.symm j)
  have hH : 1 ≤ H := le_max_left _ _
  have hM : ∀ i j, (M i j).natAbs ≤ H := fun i j => le_trans (magnitudeLe A _ _) (le_max_right _ _)
  obtain ⟨t,ht,hz,hb⟩ := h m n H hm hn hH M hM
  let v : β → Int := fun j => t (f j)
  have hv : v ≠ 0 := by
    intro hv
    apply ht
    funext j
    have e := congrFun hv (f.symm j)
    simpa [v] using e
  have hzv : A.mulVec v = 0 := by
    funext i
    have hz' := congrFun hz (e i)
    change (∑ j : Fin n, M (e i) j * t j) = 0 at hz'
    change (∑ j : β, A i j * t (f j)) = 0
    calc
      _ = ∑ j : Fin n, M (e i) j * t j := by
        rw [← Equiv.sum_comp f (fun j => M (e i) j * t j)]
        simp [M]
      _ = 0 := hz'
  have rpos : 0 ≤ ((n : Real) * max 1 ‖A‖) ^ ((m : Real) / ((n : Real)-m)) := Real.rpow_nonneg (by positivity) _
  refine ⟨v,hv,hzv,(vecNormBound v _ rpos).mpr ?_⟩
  intro j
  have q := (rootPowerIff m n H (v j).natAbs hm hn).mpr (hb (f j))
  simpa [H, normMagnitude, Nat.cast_mul, Nat.cast_max] using q

-- The other direction permits every larger integer entry bound H using monotonicity.
theorem rawToNative (h : RawSource.{u,v}) : NativeBound := by
  classical
  intro m n H hm hn hH A hA
  let A' : Matrix (ULift.{u} (Fin m)) (ULift.{v} (Fin n)) Int := fun i j => A i.down j.down
  obtain ⟨t',ht',hz',hb⟩ := h A' (by simpa using hn) (by simpa using hm)
  simp only [Fintype.card_ulift,Fintype.card_fin] at hb
  let t : Fin n → Int := fun j => t' (ULift.up j)
  have ht : t ≠ 0 := by
    intro hzero
    apply ht'
    funext j
    exact congrFun hzero j.down
  have hz : A.mulVec t = 0 := by
    funext i
    have h := congrFun hz' (ULift.up i)
    change (∑ j : ULift.{v} (Fin n), A i j.down * t' j) = 0 at h
    change (∑ j : Fin n, A i j * t' (ULift.up j)) = 0
    exact (Equiv.sum_comp (Equiv.ulift.symm : Fin n ≃ ULift.{v} (Fin n)) (fun j => A i j.down*t' j)).trans h
  have hnR : (m:Real) < n := by exact_mod_cast hn
  have epos : 0 ≤ (m:Real)/((n:Real)-m) := div_nonneg (by positivity) (sub_nonneg.mpr hnR.le)
  have hAN : ‖A'‖ ≤ (H : Real) := (Matrix.norm_le_iff (by positivity)).mpr (by intro i j; rw [intNorm]; exact_mod_cast hA i.down j.down)
  have hmH : max 1 ‖A'‖ ≤ (H : Real) := max_le (by exact_mod_cast hH) hAN
  have step : ((n:Real)*max 1 ‖A'‖)^((m:Real)/((n:Real)-m)) ≤ (((n*H:Nat):Real))^((m:Real)/((n:Real)-m)) := by
    apply Real.rpow_le_rpow (by positivity) _ epos
    push_cast
    gcongr
  refine ⟨t,ht,hz,fun j => (rootPowerIff m n H (t j).natAbs hm hn).mp ?_⟩
  exact le_trans ((vecNormBound t' _ (Real.rpow_nonneg (by positivity) _)).mp hb (ULift.up j)) step
end Peanlib.SiegelNative
#print axioms Peanlib.SiegelNative.nativeToRaw
#print axioms Peanlib.SiegelNative.rawToNative
