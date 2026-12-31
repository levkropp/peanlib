import Replay
import GraphHost
import Mathlib.Data.Nat.Periodic

namespace Peanlib.SemanticUpgrade.PeriodicCoprime
open Peanlib.Compare

abbrev G (a b g : Nat) : Prop :=
  nPair (nDvd g a) (nPair (nDvd g b) (∀ d, nDvd d a → nDvd d b → nDvd d g))

theorem gcdUniqPA (a b g h : Nat) (hg : G a b g) (hh : G a b h) : g = h :=
  Replay.exportedNegative a b g h hg hh

theorem encodeGreatest {a b g : Nat} (h : greatest a b g) : G a b g := by
  intro no
  apply no ((nDvdIff _ _).mpr h.1)
  intro rest
  apply rest ((nDvdIff _ _).mpr h.2.1)
  intro d da db
  exact (nDvdIff _ _).mpr (h.2.2 d ((nDvdIff _ _).mp da) ((nDvdIff _ _).mp db))

theorem addDvd {d a b : Nat} (ha : d ∣ a) (hb : d ∣ b) : d ∣ b + a := by
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  exact ⟨v + u, by rw [hv, hu, Nat.mul_add]⟩

theorem cancelDvd {d a b : Nat} (ha : d ∣ a) (hab : d ∣ b + a) : d ∣ b := by
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hab
  have h : d * u + b = d * v := by rw [Nat.add_comm, ← hu]; exact hv
  cases d with
  | zero =>
    rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_add] at h
    exact ⟨0, h.trans (Nat.zero_mul 0).symm⟩
  | succ d =>
    have uv : u ≤ v := Nat.le_of_mul_le_mul_left (Nat.le.intro h) (Nat.succ_pos _)
    obtain ⟨k,hk⟩ := Nat.le.dest uv
    have e : d.succ * u + b = d.succ * u + d.succ * k := h.trans ((congrArg (fun z => d.succ*z) hk).symm.trans (Nat.mul_add _ _ _))
    exact ⟨k, (readSub e).trans (undo _ _)⟩

theorem exact (a : Nat) : Function.Periodic (Nat.Coprime a) a := by
  intro b
  let g := Nat.gcd a (b+a)
  let h := Nat.gcd a b
  have gfac := gcdGreatest a (b+a)
  have hf : greatest a b g := ⟨gfac.1, cancelDvd gfac.1 gfac.2.1,
    fun d da db => gfac.2.2 d da (addDvd da db)⟩
  have gp : G a b g := encodeGreatest hf
  have hp : G a b h := encodeGreatest (gcdGreatest a b)
  have e := gcdUniqPA a b g h gp hp
  exact congrArg (fun k : Nat => k = 1) e

#print axioms gcdUniqPA
#print axioms encodeGreatest
#print axioms addDvd
#print axioms cancelDvd
#print axioms exact
end Peanlib.SemanticUpgrade.PeriodicCoprime
