import FinTupleInsert
namespace Peanlib.FinTupleInsertRev
open Peanlib.FinTableBase
open Peanlib.FinTupleIndex hiding Cert
open Peanlib.FinTupleInsert
abbrev AboveGraph (p i a:Nat) := NPair (NLt i p→a=i) (NLe p i→a=i+1)
abbrev RevAboveLaw := ∀ n p i pr ir a ar b,(p+1)+pr=n+1→(i+1)+ir=n→AboveGraph p i a→(a+1)+ar=n+1→AboveGraph pr ir b→ar=b
abbrev Cert := NPair Peanlib.FinTupleIndex.Cert RevAboveLaw
theorem tupleCert (cert:Cert) : Peanlib.FinTupleIndex.Cert := fun no=>cert (fun law _=>law no)
theorem aboveLaw (cert:Cert) : RevAboveLaw := fun n p i pr ir a ar b h1 h2 h3 h4 h5=>
  Decidable.byContradiction fun no=>cert (fun _ law=>no (law n p i pr ir a ar b h1 h2 h3 h4 h5))
theorem aboveCode {n:Nat} (p:Fin (n+1)) (i:Fin n) : AboveGraph p.val i.val (p.succAbove i).val := by
  intro no
  apply no
  · intro h
    unfold Fin.succAbove
    exact congrArg Fin.val (if_pos (show i.castSucc<p from (nLtIff _ _).mp h))
  · intro h
    unfold Fin.succAbove
    exact congrArg Fin.val (if_neg (show ¬i.castSucc<p from Nat.not_lt_of_ge ((nLeIff _ _).mp h)))
theorem revCode {n:Nat} (i:Fin n) : (i.val+1)+i.rev.val=n := addSub (Nat.succ_le_of_lt i.isLt)
theorem revAbove (cert:Cert) {n:Nat} (p:Fin (n+1)) (i:Fin n) : (p.succAbove i).rev=p.rev.succAbove i.rev :=
  Fin.eq_of_val_eq (aboveLaw cert n p.val i.val p.rev.val i.rev.val (p.succAbove i).val (p.succAbove i).rev.val
    (p.rev.succAbove i.rev).val (revCode p) (revCode i) (aboveCode p i) (revCode (p.succAbove i)) (aboveCode p.rev i.rev))
theorem revInv (cert:Cert) {n:Nat} (i:Fin n) : i.rev.rev=i := by
  have e : (i.rev.val+1)+i.val=n :=
    (Nat.add_comm (i.rev.val+1) i.val).trans ((congrArg (Nat.add i.val) (Nat.add_comm i.rev.val 1)).trans ((Nat.add_assoc _ _ _).symm.trans (revCode i)))
  exact Fin.eq_of_val_eq (revRight (tupleCert cert) n 0 i.rev.val i.rev.val i.rev.rev.val i.val (Nat.zero_add _) (revCode i.rev) e)
theorem insertSame {n:Nat} {α:Sort u} (i:Fin (n+1)) (a:α) (f:Fin n→α) : @insertCF n (fun _=>α) i a f i=a := by
  unfold insertCF
  rw [dif_pos rfl]
theorem reverseAt (cert:Cert) {n:Nat} {α:Sort u} (i:Fin (n+1)) (a:α) (f:Fin n→α) (k:Fin n) :
    @insertCF n (fun _=>α) i a f ((i.rev.succAbove k).rev)=@insertCF n (fun _=>α) i.rev a (f∘Fin.rev) (i.rev.succAbove k) := by
  rw [revAbove cert,revInv cert,insertSuccAbove (tupleCert cert),insertSuccAbove (tupleCert cert)]
  rfl
theorem insertReverse (cert:Cert) {n:Nat} {α:Sort u} (i:Fin (n+1)) (a:α) (f:Fin n→α) (j:Fin (n+1)) :
    @insertCF n (fun _=>α) i a f j.rev=@insertCF n (fun _=>α) i.rev a (f∘Fin.rev) j := by
  by_cases e:j=i.rev
  · subst j
    rw [revInv cert,insertSame,insertSame]
  · by_cases h:j<i.rev
    · let k := belowIndex i.rev j h
      have hk : i.rev.succAbove k=j := belowEq i.rev j h
      rw [←hk]
      exact reverseAt cert i a f k
    · let k := aboveIndex i.rev j (aboveOfNe i.rev j e h)
      have hk : i.rev.succAbove k=j := aboveEq i.rev j (aboveOfNe i.rev j e h)
      rw [←hk]
      exact reverseAt cert i a f k
end Peanlib.FinTupleInsertRev
#print axioms Peanlib.FinTupleInsertRev.tupleCert
#print axioms Peanlib.FinTupleInsertRev.aboveLaw
#print axioms Peanlib.FinTupleInsertRev.aboveCode
#print axioms Peanlib.FinTupleInsertRev.revCode
#print axioms Peanlib.FinTupleInsertRev.revAbove
#print axioms Peanlib.FinTupleInsertRev.revInv
#print axioms Peanlib.FinTupleInsertRev.insertSame
#print axioms Peanlib.FinTupleInsertRev.reverseAt
#print axioms Peanlib.FinTupleInsertRev.insertReverse


