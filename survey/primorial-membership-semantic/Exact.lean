import Replay
import PrimorialView
namespace Peanlib.PrimorialExact
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.PrimorialView
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
abbrev PrimorialLaws (N:Nat) := 0<cleanPrimorial N ∧ (∀ m, m≤N → cleanPrimorial m∣cleanPrimorial N) ∧ (∀ p,factorPrime p→(p∣cleanPrimorial N↔p≤N))
theorem laws (N:Nat) : PrimorialLaws N := by
  apply Stable.take; intro deny; apply Replay.exportedNegative
  intro app rest; apply rest
  intro pos rest; apply rest
  intro dvd rest; apply rest
  intro prime other
  apply tableExists app cleanPrimorial (N+1)
  intro a ax; apply ax; intro b tf
  have h0 : Cell a b 0 1 := firstCell tf
  have hN := lastCell tf
  have step := stepLaw tf
  apply deny
  refine ⟨(nLtIff _ _).mp (pos a b N (cleanPrimorial N) h0 hN step),?_,?_⟩
  · intro m hm
    exact (nDvdIff _ _).mp (dvd a b N (cleanPrimorial N) m (cleanPrimorial m) (tf m ((nLtIff _ _).mpr (Nat.lt_succ_of_le hm))) hN ((nLeIff _ _).mpr hm) step)
  · intro p hp
    exact (nBiIff (nDvdIff _ _) (nLeIff _ _)).mp (prime a b N (cleanPrimorial N) p (primePAFromValue _ hp) h0 hN step)
theorem primPos : ∀ n:Nat, 0<cleanPrimorial n := fun n=>(laws n).1
theorem primNonzero : ∀ n:Nat, cleanPrimorial n≠0 := fun n=>Nat.ne_of_gt (primPos n)
theorem primDvd : ∀ {m n:Nat}, m≤n→cleanPrimorial m∣cleanPrimorial n := fun h=>(laws _).2.1 _ h
theorem primMono : ∀ {m n:Nat}, m≤n→cleanPrimorial m≤cleanPrimorial n := fun h=>dvdSmaller (primDvd h) (primNonzero _)
theorem primMonotone : ∀ ⦃m n:Nat⦄, m≤n→cleanPrimorial m≤cleanPrimorial n := by intro m n h; exact primMono h
theorem primeDvdIff : ∀ {p n:Nat}, factorPrime p→(p∣cleanPrimorial n↔p≤n) := fun hp=>(laws _).2.2 _ hp
theorem primeDvdSelf : ∀ {p:Nat}, factorPrime p→p∣cleanPrimorial p := fun hp=>(primeDvdIff hp).mpr (Nat.le_refl _)
theorem primOddSucc : ∀ {n:Nat}, n≠1→(∃ h:Nat,n=2*h+1)→cleanPrimorial (n+1)=cleanPrimorial n := by
  intro n hn ho
  apply Stable.take; intro deny; apply Replay.exportedNegative
  intro app rest; apply rest
  intro pos rest; apply rest
  intro dvd rest; apply rest
  intro prime rest; apply rest
  intro odd self
  exact deny (odd n (cleanPrimorial n) (cleanPrimorial (n+1)) hn (fun no=>let ⟨h,e⟩:=ho; no h e) (valueStep n))
theorem primSelfLt : ∀ {n:Nat}, 2<n→n<cleanPrimorial n := by
  intro n hn
  apply Stable.take; intro deny; apply Replay.exportedNegative
  intro app rest; apply rest
  intro pos rest; apply rest
  intro dvd rest; apply rest
  intro prime rest; apply rest
  intro odd self
  apply deny; apply (nLtIff _ _).mp
  apply self n (cleanPrimorial n) ((nLtIff _ _).mpr hn) ((nLtIff _ _).mpr (primPos n))
  intro p hp
  exact (nBiIff (nDvdIff _ _) (nLeIff _ _)).mpr (primeDvdIff (primePAValue _ hp))
theorem primSelfLe : ∀ {n:Nat}, n≤cleanPrimorial n := by
  intro n
  cases n with
  | zero => exact Nat.zero_le _
  | succ n => cases n with
    | zero => exact Nat.le_refl 1
    | succ n => cases n with
      | zero => exact Nat.le_refl 2
      | succ n => exact Nat.le_of_lt (primSelfLt (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n)))))
end Peanlib.PrimorialExact
#print axioms Peanlib.PrimorialExact.primPos
#print axioms Peanlib.PrimorialExact.primNonzero
#print axioms Peanlib.PrimorialExact.primDvd
#print axioms Peanlib.PrimorialExact.primMono
#print axioms Peanlib.PrimorialExact.primMonotone
#print axioms Peanlib.PrimorialExact.primeDvdIff
#print axioms Peanlib.PrimorialExact.primeDvdSelf
#print axioms Peanlib.PrimorialExact.primOddSucc
#print axioms Peanlib.PrimorialExact.primSelfLt
#print axioms Peanlib.PrimorialExact.primSelfLe
