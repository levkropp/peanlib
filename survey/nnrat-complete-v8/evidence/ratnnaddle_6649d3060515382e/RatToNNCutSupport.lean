import NNRatLiftSupport
import NNRatSignedNormalizeSupport
namespace Peanlib.RatToNNCutSupport
open Peanlib.RatCoreBridge Peanlib.RatOrderBridge Peanlib.NNRatLiftSupport Peanlib.RatSignedNormalizeBridge

abbrev CutCert := ∀ ap an ad bp bn bd : Nat, 0<ad → 0<bd →
  (ap≤an → bn≤bp → ap*bd+bn*ad≤an*bd+bp*ad) ∧
  (ap≤an → bn<bp → ap*bd+bn*ad<an*bd+bp*ad)

theorem cutLe (cert : CutCert) {a b : Rat} (ha : rle a rzero) (hb : rle rzero b) : rle a b :=
  (ratLeCross a b).mpr ((cert _ _ _ _ _ _ (denPos a) (denPos b)).1 ((ratNonposSign a).mp ha) ((ratNonnegSign b).mp hb))

theorem cutLt (cert : CutCert) {a b : Rat} (ha : rle a rzero) (hb : rlt rzero b) : rlt a b :=
  (ratLtCross a b).mpr ((cert _ _ _ _ _ _ (denPos a) (denPos b)).2 ((ratNonposSign a).mp ha) ((ratPosSign b).mp hb))

theorem notLtOfLe {a b : Rat} (h : rle a b) : ¬ rlt b a := by
  intro e
  have k := (ratLtCross b a).mp e
  rw [revCross a b, ← revCross b a] at k
  exact Nat.not_lt_of_ge ((ratLeCross a b).mp h) k

theorem notLeOfLt {a b : Rat} (h : rlt a b) : ¬ rle b a :=
  fun e => notLtOfLe e h

theorem nonposOrPos (a : Rat) : ¬ rle a rzero → rlt rzero a := by
  intro h
  apply (ratPosSign a).mpr
  exact Nat.lt_of_not_ge (fun e => h ((ratNonposSign a).mpr e))

theorem toLe (cert : CutCert) (q : Rat) (p : NNQ) : nnle (nnTo q) p ↔ rle q p.val := by
  change rle (rmax q rzero) p.val ↔ rle q p.val
  unfold rmax
  split
  · rename_i h
    exact ⟨fun _ => cutLe cert h p.property, fun _ => p.property⟩
  · exact Iff.rfl

theorem leToPos (cert : CutCert) (p : Rat) (q : NNQ) (hq : nnlt nnzero q) : nnle q (nnTo p) ↔ rle q.val p := by
  change rle q.val (rmax p rzero) ↔ rle q.val p
  unfold rmax
  split
  · rename_i h
    exact ⟨fun e => False.elim (notLeOfLt hq e),fun e => False.elim (notLeOfLt (cutLt cert h hq) e)⟩
  · exact Iff.rfl

theorem ltTo (cert : CutCert) (p : Rat) (q : NNQ) : nnlt q (nnTo p) ↔ rlt q.val p := by
  change rlt q.val (rmax p rzero) ↔ rlt q.val p
  unfold rmax
  split
  · rename_i h
    exact ⟨fun e => False.elim (notLtOfLe q.property e), fun e => False.elim (notLtOfLe (cutLe cert h q.property) e)⟩
  · exact Iff.rfl

theorem toLtToPos (cert : CutCert) (p q : Rat) (hp : rlt rzero p) : nnlt (nnTo q) (nnTo p) ↔ rlt q p := by
  change rlt (rmax q rzero) (rmax p rzero) ↔ rlt q p
  unfold rmax
  rw [if_neg (notLeOfLt hp)]
  split
  · rename_i hq
    exact ⟨fun _ => cutLt cert hq hp,fun _ => hp⟩
  · exact Iff.rfl

theorem toLtTo (cert : CutCert) (p q : Rat) : nnlt (nnTo q) (nnTo p) ↔ rlt q p ∧ rlt rzero p := by
  by_cases hp : rle p rzero
  · have e : (nnTo p).val=rzero := by change rmax p rzero=rzero; unfold rmax; rw [if_pos hp]
    constructor
    · intro h
      change rlt (nnTo q).val (nnTo p).val at h
      rw [e] at h
      exact False.elim (notLtOfLe (nnTo q).property h)
    · intro h; exact False.elim (notLtOfLe hp h.2)
  · have h := nonposOrPos p hp
    exact ⟨fun e => ⟨(toLtToPos cert p q h).mp e,h⟩,fun e => (toLtToPos cert p q h).mpr e.1⟩

theorem toLtToNonneg (cert : CutCert) (p q : Rat) (hq : rle rzero q) : nnlt (nnTo q) (nnTo p) ↔ rlt q p := by
  by_cases hp : rle p rzero
  · have e : (nnTo p).val=rzero := by change rmax p rzero=rzero; unfold rmax; rw [if_pos hp]
    exact ⟨fun h => by
      change rlt (nnTo q).val (nnTo p).val at h
      rw [e] at h
      exact False.elim (notLtOfLe (nnTo q).property h),
      fun h => False.elim (notLtOfLe (cutLe cert hp hq) h)⟩
  · exact toLtToPos cert p q (nonposOrPos p hp)
end Peanlib.RatToNNCutSupport
#print axioms Peanlib.RatToNNCutSupport.cutLe
#print axioms Peanlib.RatToNNCutSupport.cutLt
#print axioms Peanlib.RatToNNCutSupport.toLe
#print axioms Peanlib.RatToNNCutSupport.leToPos
#print axioms Peanlib.RatToNNCutSupport.ltTo
#print axioms Peanlib.RatToNNCutSupport.toLtToPos
#print axioms Peanlib.RatToNNCutSupport.toLtTo
#print axioms Peanlib.RatToNNCutSupport.toLtToNonneg
