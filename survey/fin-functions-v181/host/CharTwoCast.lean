import CharIntCast
import Mathlib.Algebra.CharP.Two
namespace Peanlib.CharTwoCast
open Peanlib.Compare Peanlib.CharCastMod Peanlib.CharCastExact Peanlib.CharIntCast Peanlib.SignedEncoding Peanlib.SignedCongr
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem remainderTwo (n:Nat) : n%2=0 ∨ n%2=1 := by
  have hm:n%2<2:=Nat.mod_lt n (Nat.succ_pos 1)
  generalize h:n%2=r at hm ⊢
  cases r with
  | zero=>exact Or.inl rfl
  | succ r=>
    cases r with
    | zero=>exact Or.inr rfl
    | succ r=>exact False.elim (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le r))) hm)

theorem twoMulCastZero {R:Type u}[AddMonoidWithOne R](h:((2:Nat):R)=0)(q:Nat) : ((2*q:Nat):R)=0 := by
  induction q with
  | zero=>exact Nat.cast_zero
  | succ q ih=>rw [Nat.mul_succ,castAddCF,ih,h,zero_add]

theorem castModTwoWithoutClass {R:Type u}[AddMonoidWithOne R](h:((2:Nat):R)=0)(n:Nat) : (n:R)=((n%2:Nat):R) := by
  have e:=splitNat (Nat.succ_pos 1) n
  exact (congrArg (fun z:Nat=>(z:R)) e.symm).trans ((castAddCF _ _).trans ((congrArg (·+((n%2:Nat):R)) (twoMulCastZero h (n/2))).trans (zero_add _)))

theorem exact_of_one_ne_zero_of_two_eq_zero {R:Type u}[AddMonoidWithOne R](h1:(1:R)≠0)(h2:((2:Nat):R)=0) : CharP R 2 := by
  have h2':((2:Nat):R)=0 := h2
  constructor
  intro n
  have ez:(0:Nat)%2=0:=rfl
  have hd:n%2=0 ↔ 2∣n:=(⟨fun h=>h.trans ez.symm,fun h=>h.trans ez⟩ : n%2=0 ↔ n%2=0%2).trans (zeroPA 2 n)
  constructor
  · intro h
    have hmod:((n%2:Nat):R)=0:=(castModTwoWithoutClass h2' n).symm.trans h
    cases remainderTwo n with
    | inl hr=>exact hd.mp hr
    | inr hr=>exact False.elim (h1 ((Nat.cast_one (R:=R)).symm.trans ((congrArg (fun z:Nat=>(z:R)) hr).symm.trans hmod)))
  · intro h
    exact (castModTwoWithoutClass h2' n).trans ((congrArg (fun z:Nat=>(z:R)) (hd.mpr h)).trans Nat.cast_zero)

theorem exact_natCast_cases (R:Type u)[AddMonoidWithOne R][CharP R 2](n:Nat) : (n:R)=0 ∨ (n:R)=1 := by
  cases remainderTwo n with
  | inl h=>exact Or.inl ((exact_cast_eq_mod R 2 n).trans ((congrArg (fun z:Nat=>(z:R)) h).trans Nat.cast_zero))
  | inr h=>exact Or.inr ((exact_cast_eq_mod R 2 n).trans ((congrArg (fun z:Nat=>(z:R)) h).trans Nat.cast_one))
theorem exact_natCast_eq_mod {R:Type u}[AddMonoidWithOne R][CharP R 2](n:Nat) : (n:R)=((n%2:Nat):R) := exact_cast_eq_mod R 2 n

theorem exact_ofNat_eq_mod {R:Type u}[AddMonoidWithOne R][CharP R 2](n:Nat)[n.AtLeastTwo] : (OfNat.ofNat n:R)=((OfNat.ofNat n%2:Nat):R) := exact_cast_eq_mod R 2 n

theorem exact_intCast_eq_mod {R:Type u}[Ring R][CharP R 2](n:Int) : (n:R)=((n%(Int.ofNat 2)):R) := exact_intCast_eq_intCast_mod R 2

theorem exact_intCast_cases (R:Type u)[Ring R][CharP R 2](n:Int) : (n:R)=gZero ∨ (n:R)=1 := by
  obtain ⟨r,e,hr,_⟩:=remRep n (Int.ofNat 2) (Nat.succ_pos 1)
  have he:(n:R)=(r:R):=(exact_intCast_eq_mod n).trans ((congrArg (fun z:Int=>(z:R)) e).trans (castPos r))
  cases exact_natCast_cases R r with
  | inl h=>exact Or.inl (he.trans h)
  | inr h=>exact Or.inr (he.trans h)
abbrev NatEvenCF (n:Nat) := ∃ r:Nat,n=r+r
abbrev IntEvenCF (n:Int) := ∃ r:Int,n=Int.add r r

theorem natEvenModIff (n:Nat) : n%2=0 ↔ NatEvenCF n :=
  ((⟨fun h=>h,fun h=>h⟩ : n%2=0 ↔ n%2=0%2).trans (zeroPA 2 n)).trans
    ⟨fun ⟨r,h⟩=>⟨r,h.trans (Nat.two_mul r)⟩,fun ⟨r,h⟩=>⟨r,h.trans (Nat.two_mul r).symm⟩⟩
def natEvenDecision (n:Nat) : Decidable (NatEvenCF n) := decidable_of_iff (n%2=0) (natEvenModIff n)
theorem exact_natCast_eq_ite {R:Type u}[AddMonoidWithOne R][CharP R 2](n:Nat) : (n:R)=@ite R (NatEvenCF n) (natEvenDecision n) 0 1 := by
  cases remainderTwo n with
  | inl h=>rw [if_pos (natEvenModIff n|>.mp h)];exact (exact_natCast_eq_mod n).trans ((congrArg (fun z:Nat=>(z:R)) h).trans Nat.cast_zero)
  | inr h=>
    have hn:¬NatEvenCF n:=fun e=>Nat.noConfusion (h.symm.trans ((natEvenModIff n).mpr e))
    rw [if_neg hn]
    exact (exact_natCast_eq_mod n).trans ((congrArg (fun z:Nat=>(z:R)) h).trans Nat.cast_one)

theorem intTwoMul (x:Int) : Int.mul (Int.ofNat 2) x=Int.add x x := by
  have h:(rawMul (natCode 2) (encode x))=rawAdd (encode x) (encode x):=by
    rcases en:encode x with ⟨a,b⟩
    change (⟨2*a+0*b,0*a+2*b⟩:Code)=⟨a+a,b+b⟩
    rw [Nat.zero_mul,Nat.zero_mul,Nat.add_zero,Nat.zero_add,Nat.two_mul,Nat.two_mul]
  exact (mul_correct _ _ (natCode_correct 2) (decode_encode x)).symm.trans ((congrArg decode h).trans (add_correct _ _ (decode_encode x) (decode_encode x)))

theorem intEvenModIff (n:Int) : n%(Int.ofNat 2)=Int.ofNat 0 ↔ IntEvenCF n := by
  have hbal:=signedBalance 2 n (Int.ofNat 0)
  have hd:n%(Int.ofNat 2)=Int.ofNat 0 ↔ 2∣n.natAbs := by
    change n%(Int.ofNat 2)=Int.ofNat 0 ↔ _
    cases n with
    | ofNat n=>
      change _ ↔ 2∣n
      change _ ↔ (n+0)%2=(0+0)%2 at hbal
      rw [Nat.add_zero] at hbal
      exact hbal.trans (zeroPA 2 n)
    | negSucc n=>
      change _ ↔ 2∣(n+1)
      change _ ↔ (0+0)%2=((n+1)+0)%2 at hbal
      rw [Nat.add_zero] at hbal
      exact hbal.trans ((⟨Eq.symm,Eq.symm⟩ : 0%2=(n+1)%2 ↔ (n+1)%2=0%2).trans (zeroPA 2 (n+1)))
  exact hd.trans ((signedDvdMag 2 n).symm.trans ⟨fun ⟨r,h⟩=>⟨r,h.trans (intTwoMul r)⟩,fun ⟨r,h⟩=>⟨r,h.trans (intTwoMul r).symm⟩⟩)
def intEvenDecision (n:Int):Decidable (IntEvenCF n) := decidable_of_iff (n%(Int.ofNat 2)=Int.ofNat 0) (intEvenModIff n)
theorem exact_intCast_eq_ite {R:Type u}[Ring R][CharP R 2](n:Int) : (n:R)=@ite R (IntEvenCF n) (intEvenDecision n) gZero 1 := by
  obtain ⟨r,e,hr,_⟩:=remRep n (Int.ofNat 2) (Nat.succ_pos 1)
  have he:(n:R)=(r:R):=(exact_intCast_eq_mod n).trans ((congrArg (fun z:Int=>(z:R)) e).trans (castPos r))
  cases r with
  | zero=>
    rw [if_pos ((intEvenModIff n).mp e)]
    exact he.trans Nat.cast_zero
  | succ r=>
    cases r with
    | zero=>
      have hn:¬IntEvenCF n:=fun h=>Nat.noConfusion (Int.ofNat.inj (e.symm.trans ((intEvenModIff n).mpr h)))
      rw [if_neg hn]
      exact he.trans Nat.cast_one
    | succ r=>exact False.elim (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le r))) hr)
end Peanlib.CharTwoCast
#print axioms Peanlib.CharTwoCast.exact_of_one_ne_zero_of_two_eq_zero
#print axioms Peanlib.CharTwoCast.exact_natCast_cases
#print axioms Peanlib.CharTwoCast.exact_natCast_eq_mod
#print axioms Peanlib.CharTwoCast.exact_ofNat_eq_mod
#print axioms Peanlib.CharTwoCast.exact_intCast_eq_mod
#print axioms Peanlib.CharTwoCast.exact_intCast_cases



#print axioms Peanlib.CharTwoCast.exact_natCast_eq_ite
#print axioms Peanlib.CharTwoCast.exact_intCast_eq_ite



