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

theorem codedStrict : CodedStrict := by
  apply Stable.take
  intro no
  exact Peanlib.ChooseFormal.exportedNegative (fun _ x=>no x)

theorem rawStrictToCoded (h:RawStrict.{u}) : CodedStrict := by
  intro n k c f p hn hk hc hf hp
  rw [chooseValue hc,facValue hf,powValue hp,chooseNative,facNative]
  exact (nLtIff _ _).mpr (testStrict h n k hn ((nLeIff _ _).mp hk))

theorem codedStrictToRaw (h:CodedStrict) : RawStrict.{u} := by
  apply testStrictTo
  intro n k hn hk
  have hp := (nLtIff _ _).mp (h n k (chooseNat n k) (facNat k) (Nat.pow n k) hn ((nLeIff _ _).mpr hk) (chooseWitness app n k) (facWitness app k) (powerWitness app n k))
  rw [chooseNative,facNative] at hp
  exact hp

theorem strictEquivalence : RawStrict.{u} ↔ CodedStrict := ⟨rawStrictToCoded,codedStrictToRaw⟩

end Peanlib.ChooseSemifield
#print axioms Peanlib.ChooseSemifield.app
#print axioms Peanlib.ChooseSemifield.codedStrict
#print axioms Peanlib.ChooseSemifield.rawStrictToCoded
#print axioms Peanlib.ChooseSemifield.codedStrictToRaw
#print axioms Peanlib.ChooseSemifield.strictEquivalence


