import CarmOddFormal
import EulerHost
import Mathlib.NumberTheory.ArithmeticFunction.Carmichael
namespace Peanlib.CarmOddSemantic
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
  exact Peanlib.CarmOddFormal.exportedNegative (fun a _ => no a)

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

theorem nleft {P Q:Prop} [Stable P] (h:NPair P Q) : P := Stable.take fun no=>h fun p _=>no p
theorem nright {P Q:Prop} [Stable Q] (h:NPair P Q) : Q := Stable.take fun no=>h fun _ q=>no q

theorem graphUnique (n k l:Nat) (hk:LamPA n k) (hl:LamPA n l) : k=l := by
  by_cases hn:n=0
  · exact ((nleft hk) hn).trans (((nleft hl) hn).symm)
  · have hp : NLt 0 n := (nLtIff _ _).mpr (Nat.pos_of_ne_zero hn)
    have ak : LeastPA n k := (nright hk) hp
    have al : LeastPA n l := (nright hl) hp
    exact Nat.le_antisymm ((nLeIff _ _).mp ((nright ak) l (nleft al))) ((nLeIff _ _).mp ((nright al) k (nleft ak)))

theorem primeRawIff (p:Nat) : PrimePA p ↔ Nat.Prime p := by
  constructor
  · intro h
    apply Nat.prime_def.mpr
    refine ⟨(nLtIff _ _).mp (nleft h),?_⟩
    intro d hd
    by_cases e:d=1
    · exact Or.inl e
    · exact Or.inr ((nright h) d ((nDvdIff _ _).mpr hd) e)
  · intro hp deny
    apply deny
    · exact (nLtIff _ _).mpr (Nat.prime_def.mp hp).1
    · intro d hd ne
      exact ((Nat.prime_def.mp hp).2 d ((nDvdIff _ _).mp hd)).resolve_left ne

abbrev Raw := ∀ {p:Nat} (n:Nat), Nat.Prime p → p≠2 → ArithmeticFunction.carmichael (p^n)=Nat.totient (p^n)
abbrev Coded := ∀ p n m l t, PrimePA p → p≠2 → PowPA p n m → LamPA m l → CountPA m m t → l=t

theorem codedTarget : Coded := by
  apply Stable.take
  intro no
  exact Peanlib.CarmOddFormal.exportedNegative (fun _ x=>no x)

theorem rawToCoded (h:Raw) : Coded := by
  intro p n m l t hp hp2 hpow hl ht
  have hm := powerGraphValue p n m hpow
  have el := graphUnique m l _ hl (nativeLambdaGraph m)
  have et := totValue m t ht
  rw [el,et,hm]
  exact h n ((primeRawIff _).mp hp) hp2

theorem codedToRaw (h:Coded) : Raw := by
  intro p n hp hp2
  exact h p n _ _ _ ((primeRawIff _).mpr hp) hp2 (powerWitness app p n) (nativeLambdaGraph (p^n)) (totWitness app (p^n))

theorem semantic : Raw ↔ Coded := ⟨rawToCoded,codedToRaw⟩
end Peanlib.CarmOddSemantic
#print axioms Peanlib.CarmOddSemantic.app
#print axioms Peanlib.CarmOddSemantic.graphUnique
#print axioms Peanlib.CarmOddSemantic.codedTarget
#print axioms Peanlib.CarmOddSemantic.rawToCoded
#print axioms Peanlib.CarmOddSemantic.codedToRaw
#print axioms Peanlib.CarmOddSemantic.semantic
