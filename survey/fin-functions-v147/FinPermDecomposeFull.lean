import FinPermDecomposeExact
namespace Peanlib.FinPermDecomposeFull
open Peanlib.FinPermDecomposeCF
set_option linter.unusedVariables false
theorem encodeDecodeCF {n:Nat} (o:Option (Fin n)) : encodeCF (decodeCF o)=o := by
  cases o with
  | none => rw [decodeNoneCF,encodeZeroCF]
  | some a => rw [decodeSomeCF,encodeSuccCF]
private theorem swapInv {n:Nat} (a b r:Option (Fin n)) : optionSwapCF a b (optionSwapCF a b r)=r := by
  by_cases h:r=a
  · subst r
    unfold optionSwapCF
    rw [if_pos rfl]
    by_cases e:b=a
    · rw [if_pos e]; exact e
    · rw [if_neg e,if_pos rfl]
  · by_cases e:r=b
    · subst r
      unfold optionSwapCF
      rw [if_neg h,if_pos rfl,if_pos rfl]
    · unfold optionSwapCF
      rw [if_neg h,if_neg e,if_neg h,if_neg e]
private theorem mapLeft {n:Nat} (e:Equiv.Perm (Fin n)) (o:Option (Fin n)) : Option.map e.invFun (Option.map e.toFun o)=o := by
  cases o with
  | none => rfl
  | some a => exact congrArg some (e.left_inv a)
private theorem mapRight {n:Nat} (e:Equiv.Perm (Fin n)) (o:Option (Fin n)) : Option.map e.toFun (Option.map e.invFun o)=o := by
  cases o with
  | none => rfl
  | some a => exact congrArg some (e.right_inv a)
def decompBackCF {n:Nat} (p:Fin (n+1)) (e:Equiv.Perm (Fin n)) (k:Fin (n+1)) : Fin (n+1) :=
  decodeCF (Option.map e.invFun (optionSwapCF none (encodeCF p) (encodeCF k)))
private theorem decompLeftInv {n:Nat} (p:Fin (n+1)) (e:Equiv.Perm (Fin n)) (k:Fin (n+1)) :
    decompBackCF p e (decompFwdCF p e k)=k := by
  unfold decompBackCF decompFwdCF
  rw [encodeDecodeCF,swapInv,mapLeft,decodeEncodeCF]
private theorem decompRightInv {n:Nat} (p:Fin (n+1)) (e:Equiv.Perm (Fin n)) (k:Fin (n+1)) :
    decompFwdCF p e (decompBackCF p e k)=k := by
  unfold decompBackCF decompFwdCF
  rw [encodeDecodeCF,mapRight,swapInv,decodeEncodeCF]
def decompPermCF {n:Nat} (p:Fin (n+1)) (e:Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) :=
  ⟨decompFwdCF p e,decompBackCF p e,decompLeftInv p e,decompRightInv p e⟩
def decompPermRaw {n:Nat} (p:Fin (n+1)) (e:Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) :=
  Equiv.Perm.decomposeFin.symm (p,e)
end Peanlib.FinPermDecomposeFull
#print axioms Peanlib.FinPermDecomposeFull.decompPermCF
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let .ok true := Kernel.isDefEq env {} (mkConst `Peanlib.FinPermDecomposeFull.decompPermRaw) (mkConst `Peanlib.FinPermDecomposeFull.decompPermCF) | throwError "full raw Fin permutation decomposition record mismatch"
  IO.println "kernel native whole arbitrary Fin permutation decomposition identity"