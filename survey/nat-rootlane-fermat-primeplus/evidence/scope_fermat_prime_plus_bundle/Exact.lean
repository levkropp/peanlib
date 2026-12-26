import GraphBridge
import Mathlib.NumberTheory.Fermat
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

theorem boundedZero (P : Nat → Prop) : (∃ k, k≤0 ∧ P k) ↔ P 0 := by
  constructor
  · intro ⟨k,h,hp⟩
    exact (Nat.le_antisymm h (Nat.zero_le _)) ▸ hp
  · intro hp
    exact ⟨0,Nat.le_refl _,hp⟩
theorem boundedSucc (P : Nat → Prop) (n : Nat) : (∃ k,k≤n+1 ∧ P k) ↔ ((∃ k,k≤n ∧ P k) ∨ P (n+1)) := by
  constructor
  · intro ⟨k,h,hp⟩
    cases Nat.eq_or_lt_of_le h with
    | inl he => exact Or.inr (he ▸ hp)
    | inr hl => exact Or.inl ⟨k,Nat.le_of_lt_succ hl,hp⟩
  · intro h
    cases h with
    | inl e => obtain ⟨k,hk,hp⟩ := e; exact ⟨k,Nat.le_trans hk (Nat.le_succ _),hp⟩
    | inr h => exact ⟨n+1,Nat.le_refl _,h⟩
def boundedDec (P : Nat → Prop) (inst : DecidablePred P) : (n : Nat) → Decidable (∃ k,k≤n ∧ P k)
  | 0 => @decidable_of_iff _ _ (boundedZero P).symm (inst 0)
  | n+1 => @decidable_of_iff _ _ (boundedSucc P n).symm (@instDecidableOr _ _ (boundedDec P inst n) (inst (n+1)))
end Peanlib.MersennePrimeView

namespace Peanlib.FermatPrimePlusExact
open Peanlib.Compare Peanlib.MersennePrimeView
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
theorem exactPrimePlus : ∀ {a n : Nat}, 1<a → n≠0 → znatPrime (Nat.pow a n+1) → ∃ k : Nat, n = Nat.pow 2 k := by
  intro a n ha hn H
  have p := (nPrimeIff _).mpr ((primeViewIff _).mp H)
  have E : ∃ k : Nat, k≤n ∧ n=Nat.pow 2 k := by
    let := boundedDec (fun k => n=Nat.pow 2 k) (fun _ => inferInstance) n
    apply Decidable.byContradiction
    intro deny
    apply Replay.exportedNegative
    intro total law
    exact law a n (Nat.pow a n) ((nleIff _ _).mpr ha) hn ((nPowerIff total a n _).mpr rfl) p
      (fun k eqPair => eqPair (fun kl kp => deny ⟨k,(nleIff _ _).mp kl,(nPowerIff total 2 k n).mp kp⟩))
  obtain ⟨k,hk,e⟩ := E
  exact ⟨k,e⟩
end Peanlib.FermatPrimePlusExact
#print axioms Peanlib.FermatPrimePlusExact.exactPrimePlus
