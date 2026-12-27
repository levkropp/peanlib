-- Compact exact byte-body extraction from published audited native finite folds.
import CanonicalSupport
open Peanlib.ScopeListSum Peanlib.MatrixDotFinite
namespace Peanlib.QuiverFoldSupport
universe u
set_option maxHeartbeats 0
abbrev C:=Replay.exportedNegative
theorem foldSnoc {A:Type u}(op:A→A→A)(e:A)(lh:∀ x,op e x=x)(rh:∀ x,op x e=x)(assoc:∀ x y z,op (op x y) z=op x (op y z))(l:List A)(x:A) : (l++[x]).foldr op e=op (l.foldr op e) x := by
  induction l with
  | nil=>exact (rh x).trans (lh x).symm
  | cons a l ih=>exact (congrArg (op a) ih).trans (assoc a _ x).symm

theorem unshiftIndexCF (n i:Nat)(h:i+1<n+1):i<n := (nLtIff _ _).mp (unshiftC C n i ((nLtIff _ _).mpr h))
theorem takeStepPA {A:Type u}(l:List A)(i:Nat)(h:i<l.length):l.take (i+1)=l.take i++[l.get ⟨i,h⟩] := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ h)
  | cons a l ih=>cases i with
    | zero=>rfl
    | succ i=>exact congrArg (List.cons a) (ih i (unshiftIndexCF l.length i h))
theorem dropStepPA {A:Type u}(l:List A)(i:Nat)(h:i<l.length):l.drop i=l.get ⟨i,h⟩::l.drop (i+1) := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ h)
  | cons a l ih=>cases i with
    | zero=>rfl
    | succ i=>exact ih i (unshiftIndexCF l.length i h)
theorem takeGE {A:Type u}(l:List A)(i:Nat)(h:l.length≤i):l.take i=l := by
  induction l generalizing i with
  | nil=>cases i <;> rfl
  | cons a l ih=>cases i with
    | zero=>exact False.elim (Nat.not_succ_le_zero _ h)
    | succ i=>exact congrArg (List.cons a) (ih i (Nat.le_of_succ_le_succ h))
theorem dropGE {A:Type u}(l:List A)(i:Nat)(h:l.length≤i):l.drop i=[] := by
  induction l generalizing i with
  | nil=>cases i <;> rfl
  | cons a l ih=>cases i with
    | zero=>exact False.elim (Nat.not_succ_le_zero _ h)
    | succ i=>exact ih i (Nat.le_of_succ_le_succ h)
theorem foldSplitPA {A:Type u}(op:A→A→A)(e:A)(lh:∀ a,op e a=a)(rh:∀ a,op a e=a)(assoc:∀ a b c,op (op a b) c=op a (op b c))(l:List A)(i:Nat) :op ((l.take i).foldr op e) ((l.drop i).foldr op e)=l.foldr op e := by
  induction i with
  | zero=>exact lh _
  | succ i ih=>
    cases Nat.lt_or_ge i l.length with
    | inl h=>
      rw [takeStepPA l i h,foldSnoc op e lh rh assoc,assoc]
      exact (congrArg (op ((l.take i).foldr op e)) (congrArg (fun s:List A=>s.foldr op e) (dropStepPA l i h)).symm).trans ih
    | inr h=>rw [takeGE l (i+1) (Nat.le_trans h (Nat.le_succ i)),dropGE l (i+1) (Nat.le_trans h (Nat.le_succ i))];exact rh _

theorem foldPredIndexedPA {A:Type u}(op:A→A→A)(e:A)(p:A→Prop)(hom:∀ a b,p a→p b→p (op a b))(unit:p e)(l:List A)(all:∀ i:Fin l.length,p (l.get i)):p (l.foldr op e) := by
  induction l with
  | nil=>exact unit
  | cons a l ih=>
    exact hom _ _ (all ⟨0,(nLtIff _ _).mp (zeroC C l.length)⟩) (ih (fun i=>all ⟨i.val+1,(nLtIff _ _).mp (shiftC C l.length i.val ((nLtIff _ _).mpr i.isLt))⟩))


end Peanlib.QuiverFoldSupport
