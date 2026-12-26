import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Algebra.Ring.Parity
import FactorView
import PowerView
import Replay
namespace Peanlib.NatParityPowerExact
open Peanlib.ScopeListSum Peanlib.FermatPowerView
set_option maxHeartbeats 0
set_option maxRecDepth 100000
abbrev EvPA (a:Nat) := NEx fun k=>a=k+k
abbrev OdPA (a:Nat) := NEx fun k=>a=2*k+1
abbrev EvenCF (a:Nat) := ∃ k:Nat,a=k+k
abbrev OddCF (a:Nat) := ∃ k:Nat,a=2*k+1
abbrev XorCF (p q:Prop) := (p∧¬q)∨(q∧¬p)
abbrev XorPA (p q:Prop) := (NPair p (q→False)→False)→NPair q (p→False)
abbrev EvenPowerLaw := ∀ a n x, PowPA a n x→NPair (EvPA x→NPair (EvPA a) (n≠0)) (NPair (EvPA a) (n≠0)→EvPA x)
abbrev EvenPowerNZLaw := ∀ a n x, n≠0→PowPA a n x→NPair (EvPA x→EvPA a) (EvPA a→EvPA x)
abbrev OddPowerNZLaw := ∀ a n x, n≠0→PowPA a n x→NPair (OdPA x→OdPA a) (OdPA a→OdPA x)
abbrev XorLaw := ∀ n, XorPA (EvPA n) (OdPA n)
abbrev XorWitnessLaw := ∀ n, NEx fun k=>XorPA (n=2*k) (n=2*k+1)

theorem withLaws (k:AppendLaw→EvenPowerLaw→EvenPowerNZLaw→OddPowerNZLaw→XorLaw→XorWitnessLaw→False) : False := by
  apply Replay.exportedNegative
  intro app r1;apply r1
  intro ev r2;apply r2
  intro evNZ r3;apply r3
  intro od r4;apply r4
  intro xo xw;exact k app ev evNZ od xo xw

theorem evenModCF (n:Nat) : EvenCF n ↔ n%2=0 := (Peanlib.Compare.evenDvd n).trans (dvdModClean 2 n)
theorem oddModCF (n:Nat) : OddCF n ↔ n%2=1 := by
  constructor
  · rintro ⟨q,e⟩
    exact (splitUnique (Nat.mod_lt n (Nat.succ_pos 1)) (Nat.lt_succ_self 1) ((splitNat (Nat.succ_pos 1) n).trans e)).2
  · intro h
    exact ⟨n/2,(splitNat (Nat.succ_pos 1) n).symm.trans (congrArg (2*(n/2)+·) h)⟩
def evenDec (n:Nat) : Decidable (EvenCF n) := decidable_of_iff (n%2=0) (evenModCF n).symm
def oddDec (n:Nat) : Decidable (OddCF n) := decidable_of_iff (n%2=1) (oddModCF n).symm
theorem evRead (n:Nat)(h:EvPA n) : EvenCF n := (Peanlib.Compare.nEvenIff n).mp h
theorem evGraph (n:Nat)(h:EvenCF n) : EvPA n := (Peanlib.Compare.nEvenIff n).mpr h
theorem odRead (n:Nat)(h:OdPA n) : OddCF n := @Decidable.byContradiction _ (oddDec n) (fun no=>h (fun q e=>no ⟨q,e⟩))
theorem odGraph (n:Nat)(h:OddCF n) : OdPA n := fun no=>by obtain ⟨q,e⟩:=h;exact no q e

theorem exact_even_pow {m n:Nat} : EvenCF (Nat.pow m n) ↔ EvenCF m ∧ n≠0 := by
  constructor
  · intro h
    letI : Decidable (EvenCF m) := evenDec m
    apply Decidable.byContradiction;intro bad
    apply withLaws;intro app ev _ _ _ _
    exact ev m n (Nat.pow m n) (powerWitness app m n) (fun fw _=>fw (evGraph _ h) (fun e nz=>bad ⟨evRead _ e,nz⟩))
  · intro h
    letI : Decidable (EvenCF (Nat.pow m n)) := evenDec _
    apply Decidable.byContradiction;intro bad
    apply withLaws;intro app ev _ _ _ _
    exact ev m n (Nat.pow m n) (powerWitness app m n) (fun _ bw=>bw (fun reject=>reject (evGraph _ h.1) h.2) (fun q e=>bad ⟨q,e⟩))
theorem exact_even_pow' {m n:Nat}(h:n≠0) : EvenCF (Nat.pow m n) ↔ EvenCF m := by
  constructor
  · intro e
    letI : Decidable (EvenCF m) := evenDec m
    apply Decidable.byContradiction;intro bad
    apply withLaws;intro app _ ev _ _ _
    exact ev m n (Nat.pow m n) h (powerWitness app m n) (fun fw _=>bad (evRead _ (fw (evGraph _ e))))
  · intro e
    letI : Decidable (EvenCF (Nat.pow m n)) := evenDec _
    apply Decidable.byContradiction;intro bad
    apply withLaws;intro app _ ev _ _ _
    exact ev m n (Nat.pow m n) h (powerWitness app m n) (fun _ bw=>bad (evRead _ (bw (evGraph _ e))))
theorem exact_odd_pow_iff {n e:Nat}(he:e≠0) : OddCF (Nat.pow n e) ↔ OddCF n := by
  constructor
  · intro h
    letI : Decidable (OddCF n) := oddDec n
    apply Decidable.byContradiction;intro bad
    apply withLaws;intro app _ _ od _ _
    exact od n e (Nat.pow n e) he (powerWitness app n e) (fun fw _=>bad (odRead _ (fw (odGraph _ h))))
  · intro h
    letI : Decidable (OddCF (Nat.pow n e)) := oddDec _
    apply Decidable.byContradiction;intro bad
    apply withLaws;intro app _ _ od _ _
    exact od n e (Nat.pow n e) he (powerWitness app n e) (fun _ bw=>bad (odRead _ (bw (odGraph _ h))))
theorem exact_even_xor_odd (n:Nat) : XorCF (EvenCF n) (OddCF n) := by
  letI : Decidable (EvenCF n) := evenDec n
  letI : Decidable (OddCF n) := oddDec n
  apply Decidable.byContradiction;intro bad
  apply withLaws;intro _ _ _ _ xo _
  exact xo n (fun p=>p (fun ev noOd=>bad (.inl ⟨evRead _ ev,fun o=>noOd (odGraph _ o)⟩))) (fun od noEv=>bad (.inr ⟨odRead _ od,fun e=>noEv (evGraph _ e)⟩))

theorem halfOfEvenEq (n k:Nat)(h:n=2*k) : n/2=k := (splitUnique (Nat.mod_lt n (Nat.succ_pos 1)) (Nat.succ_pos 1) ((splitNat (Nat.succ_pos 1) n).trans (h.trans (Nat.add_zero _).symm))).1
theorem halfOfOddEq (n k:Nat)(h:n=2*k+1) : n/2=k := (splitUnique (Nat.mod_lt n (Nat.succ_pos 1)) (Nat.lt_succ_self 1) ((splitNat (Nat.succ_pos 1) n).trans h)).1
theorem exact_even_xor_odd' (n:Nat) : ∃ k, XorCF (n=2*k) (n=2*k+1) := by
  refine ⟨n/2,?_⟩
  apply Decidable.byContradiction;intro bad
  apply withLaws;intro _ _ _ _ _ xw
  apply xw n;intro k h
  apply h
  · intro evenPair;apply evenPair
    intro ev noOd
    have ek:n/2=k:=halfOfEvenEq n k ev
    exact bad (ek.symm ▸ (Or.inl ⟨ev,noOd⟩ : XorCF (n=2*k) (n=2*k+1)))
  · intro od noEv
    have ek:n/2=k:=halfOfOddEq n k od
    exact bad (ek.symm ▸ (Or.inr ⟨od,noEv⟩ : XorCF (n=2*k) (n=2*k+1)))
end Peanlib.NatParityPowerExact