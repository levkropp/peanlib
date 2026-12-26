import CarmichaelFormal
import EulerHost
import Mathlib.NumberTheory.ArithmeticFunction.Carmichael
namespace Peanlib.CarmichaelSemantic
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.FermatPowerView Peanlib.EulerHost
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384

abbrev ModPA (n a b:Nat) := NEx fun u=>NEx fun w=>a+n*u=b+n*w
abbrev PerPA (n k:Nat) := ∀ a x:Nat, CopPA n a → PowPA a k x → ModPA n x 1
abbrev CandPA (n k:Nat) := NPair (NLt 0 k) (PerPA n k)
abbrev LeastPA (n k:Nat) := NPair (CandPA n k) (∀ j:Nat,CandPA n j → NLe k j)
abbrev LamPA (n k:Nat) := NPair (n=0 → k=0) (NLt 0 n → LeastPA n k)

theorem app : AppendLaw := by
  apply Stable.take
  intro no
  exact CarmEulerLinked.exportedNegative (fun a _ => no a)

theorem codedTotal : ∀ n, NEx (fun l=>LamPA n l) := by
  apply Stable.take
  intro no
  exact Peanlib.CarmichaelFormal.exportedNegative (fun x _=>no x)

theorem codedUnique : ∀ n k l, LamPA n k → LamPA n l → k=l := by
  apply Stable.take
  intro no
  apply Peanlib.CarmichaelFormal.exportedNegative
  intro _ rest
  apply rest
  intro x _
  exact no x

theorem codedDvdTarget : ∀ n l k, LamPA n l → CountPA n n k → nDvd l k := by
  apply Stable.take
  intro no
  apply Peanlib.CarmichaelFormal.exportedNegative
  intro _ rest
  apply rest
  intro _ rest'
  apply rest'
  intro x _
  exact no x

theorem perIffUnits (n k:Nat) [NeZero n] : PerPA n k ↔ ∀ u:(ZMod n)ˣ,u^k=1 := by
  constructor
  · intro hp u
    let a:Nat := (u:ZMod n).val
    have hc : Nat.Coprime a n := ZMod.val_coe_unit_coprime u
    have hmod := (nModEqIff n (Nat.pow a k) 1).mp (hp a (Nat.pow a k) (copSwap n a hc) (powerWitness app a k))
    have he := (ZMod.natCast_eq_natCast_iff' (a^k) 1 n).mpr hmod
    apply Units.ext
    change (u:ZMod n)^k=1
    rw [← ZMod.natCast_zmod_val (u:ZMod n),← Nat.cast_pow]
    simpa only [Nat.cast_one, a] using he
  · intro hp a x hc hx
    have hcop : Nat.Coprime a n := Nat.Coprime.symm ((nCoprimeIff n a).mp hc)
    let u := ZMod.unitOfCoprime a hcop
    have he := congrArg (fun t:(ZMod n)ˣ=>(t:ZMod n)) (hp u)
    change ((u:ZMod n)^k)=1 at he
    rw [ZMod.coe_unitOfCoprime] at he
    have e : ((a^k:Nat):ZMod n)=(1:Nat) := by rw [Nat.cast_pow,Nat.cast_one];exact he
    have em := (ZMod.natCast_eq_natCast_iff' (a^k) 1 n).mp e
    rw [powerGraphValue a k x hx]
    exact (nModEqIff n _ _).mpr em

theorem nativeLambdaGraph (n:Nat) : LamPA n (ArithmeticFunction.carmichael n) := by
  cases n with
  | zero =>
    intro no
    apply no
    · intro _; rfl
    · intro h
      exact False.elim (Nat.not_lt_zero _ ((nLtIff 0 0).mp h))
  | succ n =>
    let h : Monoid.ExponentExists ((ZMod (n+1))ˣ) := Monoid.ExponentExists.of_finite
    change LamPA (n+1) (Nat.find h)
    intro no
    apply no
    · intro he; contradiction
    · intro hpos deny
      apply deny
      · intro d
        exact d ((nLtIff 0 _).mpr (Nat.find_spec h).1) ((perIffUnits (n+1) _).mpr (Nat.find_spec h).2)
      · intro j hj
        have hposj : NLt 0 j := Stable.take (fun no=>hj fun p _=>no p)
        have hpj : PerPA (n+1) j := Stable.take (fun no=>hj fun _ p=>no p)
        exact (nLeIff _ _).mpr (Nat.find_min' h ⟨(nLtIff _ _).mp hposj,(perIffUnits (n+1) _).mp hpj⟩)

theorem countValue (n k z:Nat) (h:CountPA n k z) : z=tally (coprimeTest n) k := by
  apply Decidable.byContradiction
  intro bad
  apply h
  intro a ha
  apply ha
  intro b cells
  apply cells
  intro first rest
  apply rest
  intro step last
  have atIndex : ∀ i, i≤k → Cell a b i (tally (coprimeTest n) i) := by
    intro i hi
    induction i with
    | zero => exact first
    | succ i ih =>
      have pt := step i _ ((nLtIff _ _).mpr hi) (ih (Nat.le_of_lt hi))
      by_cases hcop : Nat.gcd n i=1
      · have hc : CopPA n i := (nCoprimeIff _ _).mpr hcop
        have v : coprimeTest n i=true := decide_eq_true hcop
        rw [tally,if_pos v]
        apply Stable.take
        intro no
        exact pt fun yes _ => no (yes hc)
      · have hc : ¬ CopPA n i := fun h=>hcop ((nCoprimeIff _ _).mp h)
        have v : ¬ coprimeTest n i=true := fun e=>hcop (of_decide_eq_true e)
        rw [tally,if_neg v]
        apply Stable.take
        intro no
        exact pt fun _ noCop => no (noCop hc)
  exact bad (cellUnique last (atIndex k (Nat.le_refl _)))

theorem totValue (n t:Nat) (h:CountPA n n t) : t=Nat.totient n :=
  (countValue n n t h).trans (phiValue n).symm

theorem rawDvdToCoded (h:∀ n:Nat,ArithmeticFunction.carmichael n ∣ Nat.totient n) :
    ∀ n l t, LamPA n l → CountPA n n t → nDvd l t := by
  intro n l t hl ht
  have el := codedUnique n l (ArithmeticFunction.carmichael n) hl (nativeLambdaGraph n)
  have et := totValue n t ht
  rw [el,et]
  exact (nDvdIff _ _).mpr (h n)

theorem codedDvdToRaw (h:∀ n l t, LamPA n l → CountPA n n t → nDvd l t) :
    ∀ n:Nat,ArithmeticFunction.carmichael n ∣ Nat.totient n := by
  intro n
  exact (nDvdIff _ _).mp (h n _ _ (nativeLambdaGraph n) (totWitness app n))

abbrev Raw := ∀ n:Nat,ArithmeticFunction.carmichael n ∣ Nat.totient n
abbrev Coded := ∀ n l t, LamPA n l → CountPA n n t → nDvd l t
theorem semanticDvd :
    (∀ n:Nat,ArithmeticFunction.carmichael n ∣ Nat.totient n) ↔
    (∀ n l t, LamPA n l → CountPA n n t → nDvd l t) :=
  ⟨rawDvdToCoded,codedDvdToRaw⟩
abbrev RawPow := ∀ {n:Nat},∀ a:(ZMod n)ˣ,a^ArithmeticFunction.carmichael n=1
abbrev CodedPow := ∀ n l, LamPA n l → PerPA n l

theorem codedPowTarget : CodedPow := by
  apply Stable.take
  intro no
  apply Peanlib.CarmichaelFormal.exportedNegative
  intro _ rest
  apply rest
  intro _ rest'
  apply rest'
  intro _ rest''
  apply rest''
  intro _ target
  exact no target

theorem rawPowToCoded (h:RawPow) : CodedPow := by
  intro n l hl
  cases n with
  | zero =>
    have el : l=0 := Stable.take fun no=>hl fun f _=>no (f rfl)
    intro a x _ hx
    subst l
    rw [powerGraphValue a 0 x hx]
    exact (nModEqIff 0 1 1).mpr rfl
  | succ n =>
    have e := codedUnique (n+1) l (ArithmeticFunction.carmichael (n+1)) hl (nativeLambdaGraph (n+1))
    rw [e]
    exact (perIffUnits (n+1) _).mpr (fun u=>h u)

theorem codedPowToRaw (h:CodedPow) : RawPow := by
  intro n a
  cases n with
  | zero =>
    change a^0=1
    exact pow_zero _
  | succ n =>
    exact (perIffUnits (n+1) _).mp (h (n+1) _ (nativeLambdaGraph (n+1))) a

theorem semanticPow : RawPow ↔ CodedPow := ⟨rawPowToCoded,codedPowToRaw⟩
end Peanlib.CarmichaelSemantic
#print axioms Peanlib.CarmichaelSemantic.app
#print axioms Peanlib.CarmichaelSemantic.codedTotal
#print axioms Peanlib.CarmichaelSemantic.codedUnique
#print axioms Peanlib.CarmichaelSemantic.codedDvdTarget
#print axioms Peanlib.CarmichaelSemantic.perIffUnits
#print axioms Peanlib.CarmichaelSemantic.nativeLambdaGraph
#print axioms Peanlib.CarmichaelSemantic.countValue
#print axioms Peanlib.CarmichaelSemantic.totValue
#print axioms Peanlib.CarmichaelSemantic.rawDvdToCoded
#print axioms Peanlib.CarmichaelSemantic.codedDvdToRaw
#print axioms Peanlib.CarmichaelSemantic.semanticDvd




#print axioms Peanlib.CarmichaelSemantic.codedPowTarget
#print axioms Peanlib.CarmichaelSemantic.rawPowToCoded
#print axioms Peanlib.CarmichaelSemantic.codedPowToRaw
#print axioms Peanlib.CarmichaelSemantic.semanticPow

