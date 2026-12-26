import Replay
import GraphHost
import CharView
namespace Peanlib.ModCharExact
open Peanlib.Compare Peanlib.ModChar
set_option maxRecDepth 4096
theorem range4 (r : Nat) (h : r<4) : r=0 ∨ r=1 ∨ r=2 ∨ r=3 := by
  apply Decidable.byContradiction
  intro deny
  apply Replay.exportedNegative
  intro previous signed
  apply previous
  intro four rest
  exact deny ((fun e => Or.inr (Or.inr (Or.inr (e)))) (four r ((nltIff _ _).mpr h) (fun e => deny (Or.inl e)) (fun e => deny (Or.inr (Or.inl e))) (fun e => deny (Or.inr (Or.inr (Or.inl e))))))
theorem range8 (r : Nat) (h : r<8) : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 := by
  apply Decidable.byContradiction
  intro deny
  apply Replay.exportedNegative
  intro previous signed
  apply previous
  intro four rest
  apply rest
  intro eight tail
  exact deny ((fun e => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (e)))))))) (eight r ((nltIff _ _).mpr h) (fun e => deny (Or.inl e)) (fun e => deny (Or.inr (Or.inl e))) (fun e => deny (Or.inr (Or.inr (Or.inl e)))) (fun e => deny (Or.inr (Or.inr (Or.inr (Or.inl e))))) (fun e => deny (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e)))))) (fun e => deny (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e))))))) (fun e => deny (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e))))))))))
theorem smallRem (m r : Nat) (h : r<m) : r%m=r := by
  apply Decidable.byContradiction
  intro deny
  apply Replay.exportedNegative
  intro previous signed
  apply previous
  intro four tail
  apply tail
  intro eight rest
  apply rest
  intro small parity
  exact deny (small m r (r%m) (r/m) ((nltIff _ _).mpr h) ((nltIff _ _).mpr (Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) h))) (splitNat (Nat.lt_of_le_of_lt (Nat.zero_le _) h) r))
theorem parityRem (m n d : Nat) (h : m=2*d) (hm : 0<m) : n%2=(n%m)%2 := by
  apply Decidable.byContradiction
  intro deny
  apply Replay.exportedNegative
  intro previous signed
  apply previous
  intro four tail
  apply tail
  intro eight rest
  apply rest
  intro small parity
  exact deny (parity n m (n/m) (n%m) d (n/2) (n%2) ((n%m)/2) ((n%m)%2) h (splitNat hm n).symm (splitNat (show 0<2 by decide) n).symm (splitNat (show 0<2 by decide) (n%m)).symm ((nltIff _ _).mpr (Nat.mod_lt _ (show 0<2 by decide))) ((nltIff _ _).mpr (Nat.mod_lt _ (show 0<2 by decide))))
def castN (m k : Nat) (h : 0<m) : Fin m := ⟨k%m,Nat.mod_lt _ h⟩
theorem castNmod (m n:Nat) (h:0<m) : castN m n h=castN m (n%m) h := by
  apply Fin.ext
  exact (smallRem m (n%m) (Nat.mod_lt _ h)).symm
theorem char4Quadratic : ∀ a : ZMod 4, char4 a=0 ∨ char4 a=1 ∨ char4 a=-1 := by
  intro a
  change Fin 4 at a
  rcases range4 a.val a.isLt with h0 | h1 | h2 | h3
  · have E : a=(⟨0, by decide⟩ : Fin 4) := Fin.ext h0
    rw [E]
    exact Or.inl rfl
  · have E : a=(⟨1, by decide⟩ : Fin 4) := Fin.ext h1
    rw [E]
    exact Or.inr (Or.inl rfl)
  · have E : a=(⟨2, by decide⟩ : Fin 4) := Fin.ext h2
    rw [E]
    exact Or.inl rfl
  · have E : a=(⟨3, by decide⟩ : Fin 4) := Fin.ext h3
    rw [E]
    exact Or.inr (Or.inr rfl)
theorem char4NatMod : ∀ n : Nat, char4 (castN 4 n (by decide)) = char4 (castN 4 (n%4) (by decide)) := fun n => congrArg char4 (castNmod 4 n (by decide))
theorem char4NatIf : ∀ n : Nat, char4 (castN 4 n (by decide)) = if n%2=0 then 0 else if n%4=1 then 1 else -1 := by
  intro n
  rw [parityRem 4 n 2 rfl (by decide)]
  rcases range4 (n%4) (Nat.mod_lt _ (by decide)) with h0 | h1 | h2 | h3
  · have E : castN 4 n (by decide) = (⟨0, by decide⟩ : Fin 4) := Fin.ext h0
    rw [E,h0]
    rfl
  · have E : castN 4 n (by decide) = (⟨1, by decide⟩ : Fin 4) := Fin.ext h1
    rw [E,h1]
    rfl
  · have E : castN 4 n (by decide) = (⟨2, by decide⟩ : Fin 4) := Fin.ext h2
    rw [E,h2]
    rfl
  · have E : castN 4 n (by decide) = (⟨3, by decide⟩ : Fin 4) := Fin.ext h3
    rw [E,h3]
    rfl
theorem char4Nat1 : ∀ {n:Nat}, n%4=1 → char4 (castN 4 n (by decide))=1 := by
  intro n h
  rw [char4NatIf,parityRem 4 n 2 rfl (by decide),h]
  rfl
theorem char4Nat3 : ∀ {n:Nat}, n%4=3 → char4 (castN 4 n (by decide))=-1 := by
  intro n h
  rw [char4NatIf,parityRem 4 n 2 rfl (by decide),h]
  rfl
theorem char8Quadratic : ∀ a : ZMod 8, char8 a=0 ∨ char8 a=1 ∨ char8 a=-1 := by
  intro a
  change Fin 8 at a
  rcases range8 a.val a.isLt with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · have E : a=(⟨0, by decide⟩ : Fin 8) := Fin.ext h0
    rw [E]
    exact Or.inl rfl
  · have E : a=(⟨1, by decide⟩ : Fin 8) := Fin.ext h1
    rw [E]
    exact Or.inr (Or.inl rfl)
  · have E : a=(⟨2, by decide⟩ : Fin 8) := Fin.ext h2
    rw [E]
    exact Or.inl rfl
  · have E : a=(⟨3, by decide⟩ : Fin 8) := Fin.ext h3
    rw [E]
    exact Or.inr (Or.inr rfl)
  · have E : a=(⟨4, by decide⟩ : Fin 8) := Fin.ext h4
    rw [E]
    exact Or.inl rfl
  · have E : a=(⟨5, by decide⟩ : Fin 8) := Fin.ext h5
    rw [E]
    exact Or.inr (Or.inr rfl)
  · have E : a=(⟨6, by decide⟩ : Fin 8) := Fin.ext h6
    rw [E]
    exact Or.inl rfl
  · have E : a=(⟨7, by decide⟩ : Fin 8) := Fin.ext h7
    rw [E]
    exact Or.inr (Or.inl rfl)
theorem char8NatMod : ∀ n : Nat, char8 (castN 8 n (by decide)) = char8 (castN 8 (n%8) (by decide)) := fun n => congrArg char8 (castNmod 8 n (by decide))
theorem char8NatIf : ∀ n : Nat, char8 (castN 8 n (by decide)) = if n%2=0 then 0 else if n%8=1 ∨ n%8=7 then 1 else -1 := by
  intro n
  rw [parityRem 8 n 4 rfl (by decide)]
  rcases range8 (n%8) (Nat.mod_lt _ (by decide)) with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · have E : castN 8 n (by decide) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h0
    rw [E,h0]
    rfl
  · have E : castN 8 n (by decide) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h1
    rw [E,h1]
    rfl
  · have E : castN 8 n (by decide) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h2
    rw [E,h2]
    rfl
  · have E : castN 8 n (by decide) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h3
    rw [E,h3]
    rfl
  · have E : castN 8 n (by decide) = (⟨4, by decide⟩ : Fin 8) := Fin.ext h4
    rw [E,h4]
    rfl
  · have E : castN 8 n (by decide) = (⟨5, by decide⟩ : Fin 8) := Fin.ext h5
    rw [E,h5]
    rfl
  · have E : castN 8 n (by decide) = (⟨6, by decide⟩ : Fin 8) := Fin.ext h6
    rw [E,h6]
    rfl
  · have E : castN 8 n (by decide) = (⟨7, by decide⟩ : Fin 8) := Fin.ext h7
    rw [E,h7]
    rfl
theorem char8pQuadratic : ∀ a : ZMod 8, char8p a=0 ∨ char8p a=1 ∨ char8p a=-1 := by
  intro a
  change Fin 8 at a
  rcases range8 a.val a.isLt with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · have E : a=(⟨0, by decide⟩ : Fin 8) := Fin.ext h0
    rw [E]
    exact Or.inl rfl
  · have E : a=(⟨1, by decide⟩ : Fin 8) := Fin.ext h1
    rw [E]
    exact Or.inr (Or.inl rfl)
  · have E : a=(⟨2, by decide⟩ : Fin 8) := Fin.ext h2
    rw [E]
    exact Or.inl rfl
  · have E : a=(⟨3, by decide⟩ : Fin 8) := Fin.ext h3
    rw [E]
    exact Or.inr (Or.inl rfl)
  · have E : a=(⟨4, by decide⟩ : Fin 8) := Fin.ext h4
    rw [E]
    exact Or.inl rfl
  · have E : a=(⟨5, by decide⟩ : Fin 8) := Fin.ext h5
    rw [E]
    exact Or.inr (Or.inr rfl)
  · have E : a=(⟨6, by decide⟩ : Fin 8) := Fin.ext h6
    rw [E]
    exact Or.inl rfl
  · have E : a=(⟨7, by decide⟩ : Fin 8) := Fin.ext h7
    rw [E]
    exact Or.inr (Or.inr rfl)
theorem char8pNatIf : ∀ n : Nat, char8p (castN 8 n (by decide)) = if n%2=0 then 0 else if n%8=1 ∨ n%8=3 then 1 else -1 := by
  intro n
  rw [parityRem 8 n 4 rfl (by decide)]
  rcases range8 (n%8) (Nat.mod_lt _ (by decide)) with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · have E : castN 8 n (by decide) = (⟨0, by decide⟩ : Fin 8) := Fin.ext h0
    rw [E,h0]
    rfl
  · have E : castN 8 n (by decide) = (⟨1, by decide⟩ : Fin 8) := Fin.ext h1
    rw [E,h1]
    rfl
  · have E : castN 8 n (by decide) = (⟨2, by decide⟩ : Fin 8) := Fin.ext h2
    rw [E,h2]
    rfl
  · have E : castN 8 n (by decide) = (⟨3, by decide⟩ : Fin 8) := Fin.ext h3
    rw [E,h3]
    rfl
  · have E : castN 8 n (by decide) = (⟨4, by decide⟩ : Fin 8) := Fin.ext h4
    rw [E,h4]
    rfl
  · have E : castN 8 n (by decide) = (⟨5, by decide⟩ : Fin 8) := Fin.ext h5
    rw [E,h5]
    rfl
  · have E : castN 8 n (by decide) = (⟨6, by decide⟩ : Fin 8) := Fin.ext h6
    rw [E,h6]
    rfl
  · have E : castN 8 n (by decide) = (⟨7, by decide⟩ : Fin 8) := Fin.ext h7
    rw [E,h7]
    rfl
end Peanlib.ModCharExact
#print axioms Peanlib.ModCharExact.char4Quadratic
#print axioms Peanlib.ModCharExact.char8Quadratic
#print axioms Peanlib.ModCharExact.char8pQuadratic
#print axioms Peanlib.ModCharExact.char4NatMod
#print axioms Peanlib.ModCharExact.char8NatMod
#print axioms Peanlib.ModCharExact.char4NatIf
#print axioms Peanlib.ModCharExact.char8NatIf
#print axioms Peanlib.ModCharExact.char8pNatIf
#print axioms Peanlib.ModCharExact.char4Nat1
#print axioms Peanlib.ModCharExact.char4Nat3

#print axioms Peanlib.ModCharExact.range4
#print axioms Peanlib.ModCharExact.range8
#print axioms Peanlib.ModCharExact.parityRem
#print axioms Fin.ext
