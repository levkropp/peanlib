import Mathlib.Data.Int.Fib.Lemmas
import ENatPowGraphRealize
import IntFibReplay_fib_total
import IntBitSupport
namespace Peanlib.IntFib
open Peanlib.ENatPowCompare Peanlib.SignedDiv Peanlib.SignedCongr Peanlib.SignedEncoding Peanlib.SignedBits
theorem twoMulCF (z:Int) : 2*z=z+z := by
  cases z with
  | ofNat n=>
    change Int.ofNat (2*n)=Int.ofNat (n+n)
    exact congrArg Int.ofNat ((Nat.succ_mul 1 n).trans (congrArg (fun t=>t+n) (Nat.one_mul n)))
  | negSucc n=>
    change Int.negOfNat (2*(n+1))=Int.negSucc (n+n+1)
    have e : 2*(n+1)=(n+n+1).succ := by rw [Nat.succ_mul,Nat.one_mul,Nat.add_succ,Nat.succ_add]
    rw [e]
    rfl
theorem evenIffCF (z:Int) : Even z ↔ z%2=0 := by
  change (∃ a:Int,z=a+a)↔z%2=0
  constructor
  · intro h; obtain ⟨a,e⟩:=h
    exact dvdRemZero 2 z ⟨a,e.trans (twoMulCF a).symm⟩
  · intro h
    exact ⟨z/2,(edivDecompose z 2).trans ((congrArg (fun t:Int=>t+2*(z/2)) h).trans ((zeroAddCF _).trans (twoMulCF _)))⟩
def cleanDecEven (z:Int) : Decidable (Even z) :=
  decidable_of_iff (z%2=0) (evenIffCF z).symm
def iFib (z:Int) : Int :=
  if 0≤z then (fibNat z.toNat : Int)
  else @ite Int (Even z) (cleanDecEven z) (-(fibNat (-z).toNat:Int)) (fibNat (-z).toNat:Int)
theorem fibGraph (n z:Nat) : nFib n z↔z=fibNat n :=
  nFibIff IntFibReplay_fib_total.exportedNegative n z
theorem fibReal (n:Nat) : nFib n (fibNat n) := (fibGraph _ _).mpr rfl

def FibTotalCert : Prop := ∀ n:Nat,nEx (nFib n)
def FibPosCert : Prop := ∀ n x:Nat,nle 1 n→nFib n x→nle 1 x
theorem natFibPosCF (H:FibPosCert) (n:Nat) (h:0<n) : 0<fibNat n :=
  (nltIff 0 _).mp (H n _ ((nltIff 0 _).mpr h) (fibReal n))
theorem iFibOfNatCF (H:FibTotalCert) (n:Nat) : iFib (n:Int)=(fibNat n:Int) := by
  have h:nFib n (fibNat n):=(nFibIff H n _).mpr rfl
  exact congrArg Int.ofNat ((nFibIff H n _).mp h)
theorem negSuccNonnegFalse (n:Nat) : ¬0≤Int.negSucc n := by
  intro h;change (Int.negSucc n).NonNeg at h;cases h
theorem iFibNonnegCF (H:FibTotalCert) {z:Int} (h:0≤z) : iFib z=(fibNat z.toNat:Int) := by
  cases z with
  | ofNat n=>exact iFibOfNatCF H n
  | negSucc n=>exact False.elim (negSuccNonnegFalse n h)
theorem iFibZeroCF (H:nFib 0 0) : iFib 0=0 :=
  congrArg Int.ofNat ((fibGraph _ _).mp H).symm
theorem iFibOneCF (H:nFib 1 1) : iFib 1=1 :=
  congrArg Int.ofNat ((fibGraph _ _).mp H).symm
theorem iFibTwoCF (H:∀ z:Nat,nFib 2 z→z=1) : iFib 2=1 :=
  congrArg Int.ofNat (H _ (fibReal _))
theorem iFibNegOneCF (H:nFib 1 1) : iFib (-1)=1 :=
  congrArg Int.ofNat ((fibGraph _ _).mp H).symm
theorem iFibNegTwoCF (H:∀ z:Nat,nFib 2 z→z=1) : iFib (-2)=-1 :=
  congrArg (fun n:Nat=>-(Int.ofNat n)) (H _ (fibReal _))
def iOdd (z:Int) : Prop := ∃ a:Int,z=2*a+1
theorem oddRemCF {z:Int} (h:iOdd z) : z%2=1 := by
  obtain ⟨a,ha⟩:=h
  exact (quotientRemainderUnique (n:=2) (q:=a) (r:=1) (by decide) (ha.trans (intAddCommCF _ _)) (by decide) (by decide)).2.symm
theorem oddNotEvenCF {z:Int} (h:iOdd z) : ¬Even z := fun he=>by
  have h0: z%2=0:=(evenIffCF _).mp he
  have eq: (1:Int)=0 := (oddRemCF h).symm.trans h0
  cases eq
theorem oddNeZeroCF {z:Int} (h:iOdd z) : z≠0 := by
  intro eq; subst z
  have e:=oddRemCF h
  cases e
theorem iFibOddCF (H:FibTotalCert) {z:Int} (h:iOdd z) : iFib z=(fibNat z.natAbs:Int) := by
  cases z with
  | ofNat n=>exact iFibOfNatCF H n
  | negSucc n=>
    unfold iFib
    rw [if_neg (show ¬0≤Int.negSucc n from fun h=>negSuccNonnegFalse n h),if_neg (oddNotEvenCF h)]
    rfl
theorem iFibOddPosCF (H:FibPosCert) (z:Int) (h:iOdd z) : 0<iFib z := by
  rw [iFibOddCF IntFibReplay_fib_total.exportedNegative h]
  have hz:0<z.natAbs := by
    cases z with
    | ofNat n=>cases n with
      | zero=>exact False.elim (oddNeZeroCF h rfl)
      | succ n=>exact Nat.zero_lt_succ _
    | negSucc n=>exact Nat.zero_lt_succ _
  exact (Peanlib.SignedDiv.intNatLt).mpr (natFibPosCF H _ hz)
theorem iFibEqZeroCF (H:FibPosCert) (z:Int) : iFib z=0↔z=0 := by
  constructor
  · intro h
    cases z with
    | ofNat n=>
      cases n with
      | zero=>rfl
      | succ n=>
        have hp:=natFibPosCF H n.succ (Nat.zero_lt_succ _)
        change Int.ofNat (fibNat n.succ)=Int.ofNat 0 at h
        have eq:=Int.ofNat.inj h
        exact False.elim (Nat.not_lt_zero 0 (eq ▸ hp))
    | negSucc n=>
      have hp:=natFibPosCF H n.succ (Nat.zero_lt_succ _)
      have he: fibNat n.succ≠0:=fun e=>Nat.not_lt_zero 0 (e ▸ hp)
      unfold iFib at h
      rw [if_neg (show ¬0≤Int.negSucc n from fun h=>negSuccNonnegFalse n h)] at h
      cases hd:cleanDecEven (Int.negSucc n) with
      | isTrue heven=>
        rw [if_pos heven] at h
        change -Int.ofNat (fibNat n.succ)=0 at h
        generalize hv:fibNat n.succ=v at h he
        cases v with
        | zero=>exact False.elim (he rfl)
        | succ v=>cases h
      | isFalse hodd=>
        rw [if_neg hodd] at h
        change Int.ofNat (fibNat n.succ)=0 at h
        exact False.elim (he (Int.ofNat.inj h))
  · intro h;subst z;rfl
end Peanlib.IntFib
#print axioms Peanlib.IntFib.twoMulCF
#print axioms Peanlib.IntFib.evenIffCF
#print axioms Peanlib.IntFib.cleanDecEven
#print axioms Peanlib.IntFib.iFib
#print axioms Peanlib.IntFib.fibGraph
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let .ok true := Kernel.isDefEq (← getEnv) {} (mkConst ``Int.fib) (mkConst ``Peanlib.IntFib.iFib) | throwError "whole Int.fib kernel defeq failed"
 logInfo "whole Int.fib kernel defeq true"
