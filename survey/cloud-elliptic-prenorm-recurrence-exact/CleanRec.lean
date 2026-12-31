import GraphBridge
import Mathlib.NumberTheory.EllipticDivisibilitySequence
import Lean.Util.CollectAxioms
open Lean Elab Command
namespace Peanlib.EDSRec
open Peanlib.Compare

theorem evenModClean (n:Nat) : n%2=0 ↔ Even n := by
  constructor
  · intro h
    obtain ⟨k,hk⟩ := (dvdMod 2 n).mpr h
    exact ⟨k,hk.trans (Nat.two_mul k)⟩
  · intro h
    obtain ⟨k,hk⟩:=h
    exact (dvdMod 2 n).mp ⟨k,hk.trans (Nat.two_mul k).symm⟩
def cleanEvenDec (n:Nat):Decidable (Even n) := decidable_of_iff (n%2=0) (evenModClean n)
local instance (priority:=10000) cleanDecEven : DecidablePred (fun n:Nat=>Even n) := cleanEvenDec

theorem halfSplit (n:Nat) : (n/2)+(n/2)+(n%2)=n :=
  (congrArg (fun z:Nat=>z+n%2) (Nat.two_mul (n/2)).symm).trans (splitNat (by decide) n)
theorem halfLe (n:Nat) : n/2≤n :=
  Nat.le.intro ((Nat.add_assoc (n/2) (n/2) (n%2)).symm.trans (halfSplit n))
theorem halfLt (n:Nat) (hn:0<n) : n/2<n := by
  have h2 : n/2+n/2≤n := Nat.le.intro (halfSplit n)
  cases hq : n/2 with
  | zero => exact hn
  | succ k =>
    have h2' : (k+1)+(k+1)≤n := by rw [←hq]; exact h2
    exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos k)) h2'
theorem halfLift (n i:Nat) (hi:i≤4) : n/2+i<n+5 :=
  Nat.lt_of_le_of_lt ((Nat.add_le_add_right (halfLe n) i).trans (Nat.add_le_add_left hi n)) (Nat.lt_succ_self (n+4))

variable {R:Type u} [CommRing R] (b c d:R)
def stepCF (n:Nat) (rec:∀ k:Nat,k<n→R) : R :=
  match n with
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => c
  | 4 => d
  | (j+5) =>
    let m:=j/2
    if hn:Even j then
      rec (m+4) (halfLift j 4 (by decide))*rec (m+2) (halfLift j 2 (by decide))^3*(if Even m then b else 1) -
        rec (m+1) (halfLift j 1 (by decide))*rec (m+3) (halfLift j 3 (by decide))^3*(if Even m then 1 else b)
    else
      have hnpos : 0<j := by
        cases j with
        | zero => exact False.elim (hn ⟨0,rfl⟩)
        | succ k => exact Nat.succ_pos k
      have hlt : m+5<j+5 := Nat.add_lt_add_right (halfLt j hnpos) 5
      rec (m+2) (halfLift j 2 (by decide))^2*rec (m+3) (halfLift j 3 (by decide))*rec (m+5) hlt -
        rec (m+1) (halfLift j 1 (by decide))*rec (m+3) (halfLift j 3 (by decide))*rec (m+4) (halfLift j 4 (by decide))^2

def preNormCF (n:Nat):R := WellFounded.Nat.fix (fun x:Nat=>x) (stepCF b c d) n

theorem stepCongr (n:Nat) (g h:∀ k:Nat,k<n→R)
    (eq:∀ k (hg hh:k<n),g k hg=h k hh) : stepCF b c d n g=stepCF b c d n h := by
  rcases n with _|_|_|_|_|n
  all_goals try rfl
  simp only [stepCF.eq_6]
  by_cases hn : Even n
  · rw [dif_pos hn,dif_pos hn]
    repeat rw [eq]
  · rw [dif_neg hn,dif_neg hn]
    repeat rw [eq]

theorem goCongr (fuel1:Nat) : ∀ n fuel2 (h1:n<fuel1) (h2:n<fuel2),
    WellFounded.Nat.fix.go (fun x:Nat=>x) (stepCF b c d) fuel1 n h1 =
      WellFounded.Nat.fix.go (fun x:Nat=>x) (stepCF b c d) fuel2 n h2 := by
  induction fuel1 with
  | zero => intro n k hn hk;exact False.elim (Nat.not_lt_zero _ hn)
  | succ f ih =>
    intro n k hn hk
    cases k with
    | zero=>exact False.elim (Nat.not_lt_zero _ hk)
    | succ k =>
      apply stepCongr
      intro j hj1 hj2
      exact ih j k _ _

theorem fixStep (n:Nat) : preNormCF b c d n = stepCF b c d n (fun k _=>preNormCF b c d k) := by
  calc
    _ = WellFounded.Nat.fix.go (fun x:Nat=>x) (stepCF b c d) (n+1) n (Nat.lt_succ_self n) := goCongr b c d _ _ _ _ _
    _ = _ := by
      apply stepCongr
      intro j h1 h2
      exact goCongr b c d _ _ _ _ _

#print axioms evenModClean
#print axioms cleanEvenDec
#print axioms halfSplit
#print axioms halfLe
#print axioms halfLt
#print axioms halfLift
#print axioms stepCF
#print axioms preNormCF
#print axioms stepCongr
#print axioms goCongr
#print axioms fixStep
run_cmd do
 let e←getEnv
 let .ok true := Kernel.isDefEq e {} (mkConst `preNormEDS' [Level.param `u]) (mkConst `Peanlib.EDSRec.preNormCF [Level.param `u]) | throwError "native recursion not literally definitionally equal"
 IO.println "literal native preNormEDS' definition kernel equal"
end Peanlib.EDSRec
