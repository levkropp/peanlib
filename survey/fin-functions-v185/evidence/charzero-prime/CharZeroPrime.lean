import Replay
import FactorView
import Mathlib.Algebra.CharP.Basic
namespace Peanlib.CharZeroPrime
open Peanlib.Compare Peanlib.ScopeListSum
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 100000
abbrev Split (n:Nat) := NEx fun a=>NEx fun b=>NPair (NLt a n) (NPair (NLt b n) (a*b=n))
abbrev CompositeLaw := ∀ n:Nat,NLe 2 n→NPair ((PrimePA n→False)→Split n) (Split n→PrimePA n→False)
theorem cert : CompositeLaw := Replay.exportedNegative

theorem compositePA {n:Nat}(hn:2≤n)(h:¬factorPrime n) : Split n := by
  intro deny
  apply cert n ((nLeIff _ _).mpr hn)
  intro f _
  exact f (fun hp=>h (primePAValue n hp)) deny

theorem castAddCF {R:Type u}[AddMonoidWithOne R](a b:Nat) : ((a+b:Nat):R)=(a:R)+(b:R) := by
  induction b with
  | zero=>exact (add_zero (a:R)).symm.trans (congrArg ((a:R)+·) Nat.cast_zero.symm)
  | succ b ih=>exact (AddMonoidWithOne.natCast_succ (a+b)).trans ((congrArg (·+1) ih).trans ((add_assoc _ _ _).trans (congrArg ((a:R)+·) (AddMonoidWithOne.natCast_succ b).symm)))
theorem castMulCF {R:Type u}[NonAssocSemiring R](a b:Nat) : ((a*b:Nat):R)=(a:R)*(b:R) := by
  induction b with
  | zero=>exact (Nat.cast_zero).trans ((mul_zero (a:R)).symm.trans (congrArg ((a:R)*·) Nat.cast_zero.symm))
  | succ b ih=>exact (congrArg (fun z:Nat=>(z:R)) (Nat.mul_succ a b)).trans ((castAddCF (a*b) a).trans ((congrArg (·+(a:R)) ih).trans ((congrArg ((a:R)*(b:R)+·) (mul_one (a:R)).symm).trans ((mul_add _ _ _).symm.trans (congrArg ((a:R)*·) (AddMonoidWithOne.natCast_succ b).symm)))))
theorem oneNeZeroCF {R:Type u}[NonAssocSemiring R][Nontrivial R] : (1:R)≠0 := by
  intro h
  obtain ⟨a,b,hab⟩:=Nontrivial.exists_pair_ne (α:=R)
  have hz (x:R):x=0:=(mul_one x).symm.trans ((congrArg (x*·) h).trans (mul_zero x))
  exact hab ((hz a).trans (hz b).symm)

theorem allNonzero {R:Type u}[NonAssocSemiring R][NoZeroDivisors R][Nontrivial R](h:∀ p:Nat,factorPrime p→(p:R)≠0)(n:Nat)(hn:n≠0) : (n:R)≠0 := by
  induction n using Nat.strongRecOn with
  | ind n ih=>
    intro hz
    cases n with
    | zero=>exact hn rfl
    | succ n=>
      cases n with
      | zero=>exact oneNeZeroCF (R:=R) ((Nat.cast_one (R:=R)).symm.trans hz)
      | succ n=>
        have hnot:¬factorPrime n.succ.succ := fun hp=>h _ hp hz
        apply compositePA (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n))) hnot
        intro a pa
        apply pa
        intro b pb
        apply pb
        intro ha q
        apply q
        intro hb e
        have hna:a≠0:=fun he=>Nat.noConfusion ((Nat.zero_mul b).symm.trans ((congrArg (·*b) he).symm.trans e))
        have hnb:b≠0:=fun he=>Nat.noConfusion ((Nat.mul_zero a).symm.trans ((congrArg (a*·) he).symm.trans e))
        have hmul:(a:R)*(b:R)=0:=(castMulCF a b).symm.trans ((congrArg (fun z:Nat=>(z:R)) e).trans hz)
        cases eq_zero_or_eq_zero_of_mul_eq_zero hmul with
        | inl h0=>exact ih a ((nLtIff _ _).mp ha) hna h0
        | inr h0=>exact ih b ((nLtIff _ _).mp hb) hnb h0

theorem fromEqualGap {R:Type u}[NonAssocRing R]{a b k:Nat}(e:a+k=b)(h:(a:R)=(b:R)) : (k:R)=0 := by
  apply add_left_cancel (a:=(a:R))
  exact ((castAddCF a k).symm.trans ((congrArg (fun n:Nat=>(n:R)) e).trans h.symm)).trans (add_zero (a:R)).symm

theorem exact_charZero_iff_forall_prime_ne_zero (R:Type u)[NonAssocRing R][NoZeroDivisors R][Nontrivial R] : CharZero R ↔ ∀ p:Nat,factorPrime p→(p:R)≠0 := by
  constructor
  · intro h p hp h0
    have e:p=0:=@CharZero.cast_injective R _ h p 0 (h0.trans Nat.cast_zero.symm)
    exact Nat.ne_of_gt (Nat.lt_trans (Nat.zero_lt_succ 0) (factorPrimeLower p hp)) e
  · intro h
    constructor
    intro a b hab
    cases Nat.le_total a b with
    | inl hle=>
      obtain ⟨k,e⟩:=Nat.le.dest hle
      have hk:k=0:=Decidable.byContradiction (fun hn=>allNonzero h k hn (fromEqualGap e hab))
      exact ((Nat.add_zero a).symm.trans (congrArg (a+·) hk).symm).trans e
    | inr hle=>
      obtain ⟨k,e⟩:=Nat.le.dest hle
      have hk:k=0:=Decidable.byContradiction (fun hn=>allNonzero h k hn (fromEqualGap e hab.symm))
      exact (((Nat.add_zero b).symm.trans (congrArg (b+·) hk).symm).trans e).symm
end Peanlib.CharZeroPrime
#print axioms Peanlib.CharZeroPrime.cert
#print axioms Peanlib.CharZeroPrime.compositePA
#print axioms Peanlib.CharZeroPrime.allNonzero
#print axioms Peanlib.CharZeroPrime.exact_charZero_iff_forall_prime_ne_zero

