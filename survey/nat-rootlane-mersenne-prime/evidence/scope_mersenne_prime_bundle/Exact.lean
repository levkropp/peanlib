import GraphBridge
import Mathlib.NumberTheory.LucasLehmer
namespace Peanlib.MersennePrimeView
open Peanlib.Compare
@[instance_reducible] def znatMonoid : Monoid Nat where
  mul := Nat.mul
  mul_assoc := Peanlib.Compare.mulAssoc
  one := 1
  one_mul := Nat.one_mul
  mul_one := Nat.mul_one
  npow := fun k x=>Nat.pow x k
  npow_zero := fun _x=>rfl
  npow_succ := fun _k _x=>rfl

abbrev znatPrime (n:Nat) := @Irreducible Nat znatMonoid n
abbrev znatUnit (n:Nat) := @IsUnit Nat znatMonoid n

theorem znatUnitOneCF (n:Nat) : znatUnit n↔n=1 := by
  constructor
  · rintro ⟨u,rfl⟩
    have e:u.val*u.inv=1:=u.val_inv
    have h1:0<u.val:=Nat.pos_of_ne_zero (fun hz=>by rw [hz,Nat.zero_mul] at e;cases e)
    have h2:0<u.inv:=Nat.pos_of_ne_zero (fun hz=>by rw [hz,Nat.mul_zero] at e;cases e)
    have le1:u.val*1≤u.val*u.inv:=Nat.mul_le_mul_left u.val h2
    have le2:u.val≤u.val*u.inv:=Eq.mp (congrArg (fun t=>t≤u.val*u.inv) (Nat.mul_one u.val)) le1
    exact Nat.le_antisymm (Nat.le_trans le2 (Nat.le_of_eq e)) h1
  · intro e;cases e
    exact ⟨⟨1,1,rfl,rfl⟩,rfl⟩

theorem znatPrimeLowerCF (p:Nat) (h:znatPrime p) : 1<p := by
  cases p with
  | zero =>
    cases h.isUnit_or_isUnit (a:=0) (b:=0) rfl with
    | inl u => exact False.elim (Nat.noConfusion ((znatUnitOneCF 0).mp u))
    | inr u => exact False.elim (Nat.noConfusion ((znatUnitOneCF 0).mp u))
  | succ p =>
    cases p with
    | zero => exact False.elim (h.not_isUnit ((znatUnitOneCF 1).mpr rfl))
    | succ p => exact Nat.succ_lt_succ (Nat.succ_pos p)


theorem primeViewIff (p : Nat) : znatPrime p ↔ primeNat p := by
  constructor
  · intro H
    refine ⟨znatPrimeLowerCF p H,?_⟩
    intro d hd
    obtain ⟨k,e⟩ := hd
    cases H.isUnit_or_isUnit (a:=d) (b:=k) e with
    | inl u => exact Or.inl ((znatUnitOneCF _).mp u)
    | inr u =>
      have E := (znatUnitOneCF _).mp u
      exact Or.inr ((e.trans ((congrArg (Nat.mul d) E).trans (Nat.mul_one d))).symm)
  · intro H
    constructor
    · intro u
      exact Nat.not_lt_of_ge (Nat.le_of_eq ((znatUnitOneCF p).mp u)) H.1
    · intro a b E
      have D : a∣p := ⟨b,E⟩
      cases H.2 a D with
      | inl e => exact Or.inl ((znatUnitOneCF a).mpr e)
      | inr e =>
        have hp := Nat.lt_trans (Nat.zero_lt_succ _) H.1
        have ha : 0<a := e.symm ▸ hp
        have eq : a*b=a*1 := (E.symm.trans e.symm).trans (Nat.mul_one a).symm
        exact Or.inr ((znatUnitOneCF b).mpr (mulCancel ha eq))

def mersenneVal (n : Nat) := Nat.pow 2 n-1

abbrev TotalPower : Prop := ∀ a n, nEx (nTrace (fun _ x=>x*a) n)

theorem powerTotal : TotalPower := by
  intro a n deny
  apply Replay.exportedNegative
  intro total remaining
  exact total a n deny

end Peanlib.MersennePrimeView

namespace Peanlib.MersennePrimeExact
open Peanlib.Compare Peanlib.MersennePrimeView
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
theorem exactGeneral : ∀ {a n : Nat}, n≠1 → znatPrime (Nat.pow a n-1) → a=2 ∧ znatPrime n := by
  intro a n H P
  have p := (nPrimeIff _).mpr ((primeViewIff _).mp P)
  have packed : a=2 ∧ primeNat n := (nAndIff (show (a=2)↔(a=2) from Iff.rfl) (nPrimeIff n)).mp (by
    intro deny
    apply Replay.exportedNegative
    intro total pair
    apply pair
    intro law merLaw
    exact law a n (Nat.pow a n) (Nat.pow a n-1) H ((nPowerIff total a n _).mpr rfl) ((nsubIff _ _ _).mpr rfl) p deny)
  exact ⟨packed.1,(primeViewIff n).mpr packed.2⟩

theorem exactMersenne : ∀ {n : Nat}, znatPrime (mersenneVal n) → znatPrime n := by
  intro n H
  have p := (nPrimeIff _).mpr ((primeViewIff _).mp H)
  apply (primeViewIff _).mpr
  apply (nPrimeIff _).mp
  intro deny
  apply Replay.exportedNegative
  intro total pair
  apply pair
  intro general law
  exact law n (Nat.pow 2 n) (mersenneVal n) ((nPowerIff total 2 n _).mpr rfl) ((nsubIff _ _ _).mpr rfl) p deny
end Peanlib.MersennePrimeExact
#print axioms Peanlib.MersennePrimeExact.exactGeneral
#print axioms Peanlib.MersennePrimeExact.exactMersenne
