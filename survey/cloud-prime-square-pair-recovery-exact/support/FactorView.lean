import GraphHost
import Mathlib.Data.Nat.Prime.Defs
namespace Peanlib.ScopeListSum
abbrev NEx (P:Nat→Prop) := (∀ x,P x→False)→False
abbrev NPair (P Q:Prop) := (P→Q→False)→False
abbrev NLt (x y:Nat) := NEx fun k=>x.succ+k=y
abbrev DvdGraphPA (m n:Nat) := NEx fun q=>m*q=n
abbrev PrimePA (p:Nat) := NPair (NLt 1 p) (∀ d:Nat,DvdGraphPA d p→d≠1→d=p)
theorem nLtIff (x y:Nat) : NLt x y↔x<y := Peanlib.Compare.nltIff x y
@[instance_reducible] def factorMonoid : Monoid Nat where
  mul := Nat.mul
  mul_assoc := Peanlib.Compare.mulAssoc
  one := 1
  one_mul := Nat.one_mul
  mul_one := Nat.mul_one
  npow := fun k x=>Nat.pow x k
  npow_zero := fun _x=>rfl
  npow_succ := fun _k _x=>rfl

abbrev factorPrime (n : Nat) := @Irreducible Nat factorMonoid n
abbrev factorUnit (n : Nat) := @IsUnit Nat factorMonoid n

theorem factorUnitOne (n : Nat) : factorUnit n ↔ n=1 := by
  constructor
  · rintro ⟨u,rfl⟩
    have e : u.val*u.inv=1 := u.val_inv
    have h1 : 0<u.val := Nat.pos_of_ne_zero (fun hz=>by rw [hz,Nat.zero_mul] at e; cases e)
    have h2 : 0<u.inv := Nat.pos_of_ne_zero (fun hz=>by rw [hz,Nat.mul_zero] at e; cases e)
    have le1 : u.val*1≤u.val*u.inv := Nat.mul_le_mul_left u.val h2
    have le2 : u.val≤u.val*u.inv := Eq.mp (congrArg (fun t=>t≤u.val*u.inv) (Nat.mul_one u.val)) le1
    have le : u.val≤1 := Nat.le_trans le2 (Nat.le_of_eq e)
    exact Nat.le_antisymm le h1
  · intro e; cases e
    exact ⟨⟨1,1,rfl,rfl⟩,rfl⟩

theorem factorPrimeLower (p : Nat) (h : factorPrime p) : 1<p := by
  cases p with
  | zero =>
    cases h.isUnit_or_isUnit (a:=0) (b:=0) rfl with
    | inl u => exact False.elim (Nat.noConfusion ((factorUnitOne 0).mp u))
    | inr u => exact False.elim (Nat.noConfusion ((factorUnitOne 0).mp u))
  | succ p =>
    cases p with
    | zero => exact False.elim (h.not_isUnit ((factorUnitOne 1).mpr rfl))
    | succ p => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le p))

theorem primePAFromValue (p : Nat) (hp : factorPrime p) : PrimePA p := by
  intro reject
  apply reject ((nLtIff _ _).mpr (factorPrimeLower p hp))
  intro d dvd nd1
  apply Decidable.byContradiction
  intro bad
  apply dvd
  intro q e
  cases hp.isUnit_or_isUnit e.symm with
  | inl u => exact nd1 ((factorUnitOne d).mp u)
  | inr u =>
    have q1 := (factorUnitOne q).mp u
    exact bad (((congrArg (d*·) q1).trans (Nat.mul_one d)).symm.trans e)

end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.factorMonoid
#print axioms Peanlib.ScopeListSum.primePAFromValue
