import FinPermDecomposeClean
namespace Peanlib.FinPermDecomposeExact
open Peanlib.Compare Peanlib.CycleRangeInverse Peanlib.CycleRangeExact Peanlib.FinPermDecomposeCF
set_option linter.unusedVariables false
abbrev SwapG (p r y : Nat) := nPair (r = 0 → y = p) (nPair ((r ≠ 0) → (r = p) → y = 0) ((r ≠ 0) → (r ≠ p) → y = r))
abbrev ZeroLaw := ∀ p y : Nat, SwapG p 0 y → y = p
abbrev UniqueLaw := ∀ p r y z : Nat, SwapG p r y → SwapG p r z → y = z
abbrev OneLaw := ∀ n o : Nat, nRem 1 n.succ.succ o → o = 1
abbrev Cert := nPair ZeroLaw (nPair UniqueLaw OneLaw)
private theorem tagZeroGraph (p:Nat) : SwapG p 0 p := by
  intro deny
  exact deny (fun _=>rfl) (fun rest=>rest (fun h _=>(h rfl).elim) (fun h _=>(h rfl).elim))
private theorem tagHitGraph (r p:Nat) (e:r=p) (hn:r ≠ 0) : SwapG p r 0 := by
  intro deny
  exact deny (fun h=>(hn h).elim) (fun rest=>rest (fun _ _=>rfl) (fun _ h=>(h e).elim))
private theorem tagMissGraph (r p:Nat) (e:r ≠ p) (hn:r ≠ 0) : SwapG p r r := by
  intro deny
  exact deny (fun h=>(hn h).elim) (fun rest=>rest (fun _ h=>(e h).elim) (fun _ _=>rfl))
private theorem decodeSwapGraph {n:Nat} (p:Fin (n+1)) (o:Option (Fin n)) :
    SwapG p.val (decodeCF o).val (decodeCF (optionSwapCF none (encodeCF p) o)).val := by
  cases o with
  | none =>
    unfold optionSwapCF
    rw [if_pos rfl,decodeNoneCF,decodeEncodeCF]
    exact tagZeroGraph p.val
  | some x =>
    have nz : (some x:Option (Fin n)) ≠ none := by intro h; cases h
    have positive : x.val.succ ≠ 0 := fun h=>Nat.noConfusion h
    unfold optionSwapCF
    rw [if_neg nz,decodeSomeCF]
    by_cases e : some x=encodeCF p
    · rw [if_pos e,decodeNoneCF]
      have ep : x.succ=p := (decodeSomeCF x).symm.trans ((congrArg decodeCF e).trans (decodeEncodeCF p))
      exact tagHitGraph _ _ (congrArg Fin.val ep) positive
    · rw [if_neg e,decodeSomeCF]
      have ne : x.val.succ ≠ p.val := by
        intro hv
        have ep : x.succ=p := Fin.eq_of_val_eq hv
        exact e ((encodeSuccCF x).symm.trans (congrArg encodeCF ep))
      exact tagMissGraph _ _ ne positive
private theorem finSwapGraph {n:Nat} (p r:Fin (n+1)) : SwapG p.val r.val (swapCF (zeroAtCF n) p r).val := by
  unfold swapCF
  by_cases e:r=zeroAtCF n
  · subst r
    rw [if_pos rfl]
    exact tagZeroGraph _
  · rw [if_neg e]
    have nz : r.val ≠ 0 := fun h=>e (Fin.eq_of_val_eq h)
    by_cases h:r=p
    · rw [if_pos h]
      exact tagHitGraph _ _ (congrArg Fin.val h) nz
    · rw [if_neg h]
      exact tagMissGraph _ _ (fun hv=>h (Fin.eq_of_val_eq hv)) nz
theorem atZero (c:Cert) {n:Nat} (p:Fin (n+1)) (e:Equiv.Perm (Fin n)) : decompFwdCF p e (zeroAtCF n)=p := by
  have g := decodeSwapGraph p (Option.map e.toFun (encodeCF (zeroAtCF n)))
  rw [encodeZeroCF] at g
  change SwapG p.val 0 (decodeCF (optionSwapCF none (encodeCF p) none)).val at g
  apply Fin.eq_of_val_eq
  apply Decidable.byContradiction
  intro no
  have g' : SwapG p.val 0 (decompFwdCF p e (zeroAtCF n)).val := by
    unfold decompFwdCF
    rw [encodeZeroCF]
    exact g
  exact c (fun law _=>no (law _ _ g'))
theorem atSucc (c:Cert) {n:Nat} (e:Equiv.Perm (Fin n)) (p:Fin (n+1)) (x:Fin n) :
    decompFwdCF p e x.succ=swapCF (zeroAtCF n) p (e.toFun x).succ := by
  have g : SwapG p.val (e.toFun x).succ.val (decompFwdCF p e x.succ).val := by
    unfold decompFwdCF
    rw [encodeSuccCF]
    have t := decodeSwapGraph p (some (e.toFun x))
    rw [decodeSomeCF] at t
    exact t
  have h := finSwapGraph p (e.toFun x).succ
  apply Fin.eq_of_val_eq
  apply Decidable.byContradiction
  intro no
  exact c (fun _ r=>r (fun law _=>no (law _ _ _ _ g h)))
theorem atOne (c:Cert) {n:Nat} (e:Equiv.Perm (Fin (n+1))) (p:Fin (n+2)) :
    decompFwdCF p e (oneCF p)=swapCF (zeroAtCF (n+1)) p (e.toFun (zeroAtCF n)).succ := by
  have he : (oneCF p).val=1 := by
    apply Decidable.byContradiction
    intro no
    have g := (nmodIff 1 (n+2) (oneCF p).val).mpr rfl
    exact c (fun _ r=>r (fun _ law=>no (law n _ g)))
  have q : oneCF p=(zeroAtCF n).succ := Fin.eq_of_val_eq he
  rw [q]
  exact atSucc c e p (zeroAtCF n)
end Peanlib.FinPermDecomposeExact
#print axioms Peanlib.FinPermDecomposeExact.atZero
#print axioms Peanlib.FinPermDecomposeExact.atSucc
#print axioms Peanlib.FinPermDecomposeExact.atOne