import LLNativeGroupedPort
import Lean.Util.CollectAxioms
namespace Peanlib.LLSuffHost
open Peanlib.ScopeListSum

abbrev DvdPA (d n : Nat) := NEx fun q => d*q=n
abbrev PrimePA (p : Nat) := NPair (NLt 1 p) (∀ d : Nat, DvdPA d p → (d=1 → False) → d=p)
abbrev LTrace (m d k z : Nat) := NEx fun v => NEx fun A => NEx fun B =>
  NPair (RGraphPA 4 m v) (NPair (Cell A B 0 v) (NPair (LLStepPA A B k m d) (Cell A B k z)))
abbrev SuffLaw := ∀ k e N m d : Nat, LLPower k e → LLPower (k+2) N → m+1=N → LLSub m 2 d → LTrace m d k 0 → PrimePA m

@[instance_reducible] def cleanMonoid : Monoid Nat where
  mul := Nat.mul
  mul_assoc := mulAssoc
  one := 1
  one_mul := Nat.one_mul
  mul_one := Nat.mul_one
  npow := fun k x=>Nat.pow x k
  npow_zero := fun _x=>rfl
  npow_succ := fun _k _x=>rfl

abbrev CleanPrime (n : Nat) := @Irreducible Nat cleanMonoid n
abbrev CleanUnit (n : Nat) := @IsUnit Nat cleanMonoid n

theorem cleanUnitOne (n : Nat) : CleanUnit n ↔ n=1 := by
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

theorem primePAValue (p : Nat) (h : PrimePA p) : CleanPrime p := by
  have hp : 1<p := by
    apply Decidable.byContradiction
    intro bad
    apply h
    intro lo _
    exact bad ((nLtIff _ _).mp lo)
  constructor
  · intro u; exact Nat.ne_of_gt hp ((cleanUnitOne p).mp u)
  · intro a b e
    by_cases ha : a=1
    · exact Or.inl ((cleanUnitOne a).mpr ha)
    · apply Or.inr
      have ae : a=p := by
        apply Decidable.byContradiction
        intro bad
        apply h
        intro _ claim
        exact bad (claim a (fun no=>no b e.symm) ha)
      have eq : p*b=p*1 := (Eq.mp (congrArg (fun t=>p=t*b) ae) e).symm.trans (Nat.mul_one _).symm
      exact (cleanUnitOne b).mpr (Nat.eq_of_mul_eq_mul_left (Nat.lt_trans (Nat.zero_lt_succ _) hp) eq)

theorem powerWitness (app : AppendLaw) (n : Nat) : LLPower n (Nat.pow 2 n) := by
  rw [←llQAddOne n]
  exact llPowerWitness app n

abbrev RawTarget := ∀ p : Nat, 1<p → cleanLLTest p → CleanPrime (llQ p)

theorem sufficiencyConditional (law : SuffLaw) : RawTarget := by
  intro p hp test
  apply primePAValue
  intro deny
  apply LLNativePriorLinked.exportedNegative
  intro app rest; apply rest
  intro uniq rest; apply rest
  intro pos rest; apply rest
  intro ge2 rest; apply rest
  intro bound rest; apply rest
  intro negBound rest; apply rest
  intro small rest; apply rest
  intro shift rest; apply rest
  intro red rest; apply rest
  intro sqr rest; apply rest
  intro plain rest; apply rest
  intro ge3 rem
  let k := p-2
  let m := llQ p
  have p2 : k+2=p := (Nat.add_comm _ _).trans (addSub (Nat.succ_le_of_lt hp))
  have signedZero := (llResidueZeroValue app uniq pos ge2 bound negBound small shift red ge3 p hp).mp test
  have sn:=llSignedNatEqValue app uniq pos ge2 bound negBound small shift p k (Nat.succ_le_of_lt hp)
  have nz : cleanLLNat m k=0 := Int.ofNat.inj (sn.trans signedZero)
  apply llTraceWitness app m (cleanLLNat m) (fun _=>rfl) k
  intro a b first steps last
  have last0 : Cell a b k 0 := nz ▸ last
  have first0 : Cell a b 0 (4%m) := first
  have trace : LTrace m (m-2) k 0 := by
    intro no
    apply no (4%m)
    intro noV
    apply noV a
    intro noA
    apply noA b
    intro noB
    exact noB (remGraphPA 4 m) (fun no1=>no1 first0 (fun no2=>no2 steps last0))
  have powK := powerWitness app k
  have powN : LLPower (k+2) (Nat.pow 2 p) := p2.symm ▸ powerWitness app p
  exact law k (Nat.pow 2 k) (Nat.pow 2 p) m (m-2) powK powN (llQAddOne p) (llSubWitness m 2) trace deny

#print axioms cleanUnitOne
#print axioms primePAValue
#print axioms powerWitness
#print axioms sufficiencyConditional
end Peanlib.LLSuffHost
