import BernInterpret
namespace Peanlib.BernRecExactSupport
open Peanlib.BernGraph Peanlib.BernRational Peanlib.BernInterpret Peanlib.BernoulliMirror Peanlib.BernoulliRecursion
open Peanlib.RatCoreBridge Peanlib.RatAdditionBridge Peanlib.RatProductBridge Peanlib.RatDivisionBridge
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
theorem mapLoop (n i:Nat)(hi:i≤n)(xs:List (Fin n)):
    (Fin.foldr.loop n (fun k xs=>k::xs) i hi xs).map Fin.val=List.range.loop i (xs.map Fin.val) := by
  induction i generalizing xs with
  | zero=>rfl
  | succ i ih=>exact ih (Nat.le_of_lt hi) (⟨i,hi⟩::xs)
theorem rangeEq (n:Nat):(List.finRange n).map Fin.val=List.range n := mapLoop n n (Nat.le_refl _) []
theorem mapComp {α β γ:Type}(f:α→β)(g:β→γ)(xs:List α):xs.map (fun a=>g (f a))=(xs.map f).map g := by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>exact congrArg (List.cons (g (f a))) ih
theorem finRangeSum (n:Nat)(f:Nat→Rat):cleanFin n (fun k=>f k.val)=cleanRange n f := by
  unfold cleanFin cleanRange
  rw [mapComp Fin.val f,rangeEq]
theorem fromGraph (c:Cert)(n:Nat):cleanBern n=rsub ac rone (cleanFin n fun k=>rmul pc (cleanCoeff n k.val) (cleanBern k.val)) := by
  apply Decidable.byContradiction; intro no; apply total c n; intro p hp; apply hp; intro q hq
  have lhs:=interp c n p q hq
  apply hq; intro a ha; apply ha; intro b hb; apply hb; intro d hd; apply hd; intro e he; apply he; intro valid rest; apply rest; intro ep eq
  apply no
  rw [lhs]
  have H : ∀ k:Fin n,rmul pc (cleanCoeff n k.val) (cleanBern k.val)=frac (RatCFPriorPeanis.Analysis.Difference.value (term a b n k.val) (term d e n k.val)) (facNat n.succ) := by
    intro k
    have hc:=cell c a b d e n k.val (get a b k.val) (get d e k.val) valid (nleTo (Nat.le_of_lt k.isLt)) (cellRead _ _ _) (cellRead _ _ _)
    rw [interp c k.val _ _ hc]
    exact weighted c n k.val _ _ k.isLt
  rw [foldValue c a b d e n _ H]
  exact (rowFraction a b d e n p q (valid n p q (nleTo (Nat.le_refl _)) ep eq)).symm
theorem fromGraphRange (c:Cert)(n:Nat):cleanBern n=rsub ac rone (cleanRange n fun k=>rmul pc (cleanCoeff n k) (cleanBern k)) :=
  (fromGraph c n).trans (congrArg (rsub ac rone) (finRangeSum n (fun k=>rmul pc (cleanCoeff n k) (cleanBern k))))
end Peanlib.BernRecExactSupport
#print axioms Peanlib.BernRecExactSupport.rangeEq
#print axioms Peanlib.BernRecExactSupport.fromGraph
#print axioms Peanlib.BernRecExactSupport.fromGraphRange
