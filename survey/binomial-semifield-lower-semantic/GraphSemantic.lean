import ChooseFormal
import NativeModel
import ChooseGcdHost
namespace Peanlib.ChooseSemifield
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.PrimorialChooseView Peanlib.FermatPowerView Peanlib.ChooseGcdHost
universe u
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384

theorem facNative : ∀ n:Nat,facNat n=Nat.factorial n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [facNat,Nat.factorial_succ,ih]

theorem chooseNative : ∀ n k:Nat,chooseNat n k=Nat.choose n k := by
  intro n
  induction n with
  | zero => intro k;cases k <;> rfl
  | succ n ih =>
    intro k
    cases k with
    | zero => rfl
    | succ k => rw [chooseNat,Nat.choose_succ_succ,ih,ih]

abbrev SubPA (x y z:Nat) := NPair (NLe y x → y+z=x) (NLe x y → z=0)
abbrev CodedUpper := ∀ n k c f p, ChoosePA n k c → FacPA k f → PowPA n k p → NLe (f*c) p
abbrev CodedStrict := ∀ n k c f p, n≠0 → NLe 2 k → ChoosePA n k c → FacPA k f → PowPA n k p → NLt (f*c) p
abbrev CodedLower := ∀ n k r c f p, SubPA (n+1) k r → ChoosePA n k c → FacPA k f → PowPA r k p → NLe p (f*c)

theorem app : AppendLaw := by
  apply Stable.take
  intro no
  exact Peanlib.ChooseFormal.exportedNegative (fun a _=>no a)

theorem codedLower : CodedLower := by
  apply Stable.take
  intro no
  exact Peanlib.ChooseFormal.exportedNegative (fun _ x=>no x)

theorem rawLowerToCoded (h:RawLower.{u}) : CodedLower := by
  intro n k r c f p hr hc hf hp
  rw [chooseValue hc,facValue hf,powValue hp,(nsubIff _ _ _).mp hr,chooseNative,facNative]
  exact (nLeIff _ _).mpr (testLower h n k)

theorem codedLowerToRaw (h:CodedLower) : RawLower.{u} := by
  apply testLowerTo
  intro n k
  have hp := (nLeIff _ _).mp (h n k (n+1-k) (chooseNat n k) (facNat k) (Nat.pow (n+1-k) k)
    ((nsubIff _ _ _).mpr rfl) (chooseWitness app n k) (facWitness app k) (powerWitness app (n+1-k) k))

  rw [chooseNative,facNative] at hp
  exact hp

theorem lowerEquivalence : RawLower.{u} ↔ CodedLower := ⟨rawLowerToCoded,codedLowerToRaw⟩
end Peanlib.ChooseSemifield
#print axioms Peanlib.ChooseSemifield.app
#print axioms Peanlib.ChooseSemifield.codedLower
#print axioms Peanlib.ChooseSemifield.rawLowerToCoded
#print axioms Peanlib.ChooseSemifield.codedLowerToRaw
#print axioms Peanlib.ChooseSemifield.lowerEquivalence



