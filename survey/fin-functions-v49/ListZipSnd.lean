import ListOffDiagIndex
import Mathlib.Data.List.Sigma
namespace Peanlib.ListZipSnd
open Peanlib.FinTableBase
open Peanlib.FinTupleIndex
open Peanlib.ListOffDiagIndex
theorem zipSndNodup (c:Cert) {α:Type u} (l:List α) (k:Nat) : ((l.zipIdx k).map Prod.snd).Nodup := by
  induction l generalizing k with
  | nil=>exact List.Pairwise.nil
  | cons a l ih=>
    apply List.Pairwise.cons
    · intro n hm e
      obtain ⟨⟨b,j⟩,hp,hj⟩:=mapOrigin Prod.snd (l.zipIdx (k+1)) n hm
      obtain ⟨i,he,hi⟩:=zipOrigin c l (k+1) b j hp
      have e' : k+1+i.val=k := he.trans (hj.trans e.symm)
      have le := rightLow c (k+1) i.val
      have le' : NLe (k+1) k := Eq.mp (congrArg (NLe (k+1)) e') le
      exact leNotLt c (k+1) k le' ((nLtIff _ _).mpr (Nat.lt_succ_self _))
    · exact ih (k+1)
end Peanlib.ListZipSnd
#print axioms Peanlib.ListZipSnd.zipSndNodup
