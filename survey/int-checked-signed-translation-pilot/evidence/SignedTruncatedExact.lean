import Replay
import Mathlib.Data.Int.Lemmas
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedSignedTruncated
def NLe (a b:Nat) : Prop := (∀ k:Nat,a+k=b→False)→False
def NSub (a b d:Nat) : Prop := ((NLe b a→b+d=a)→(NLe a b→d=0)→False)→False
abbrev TruncCert : Prop := ∀ a b d:Nat,NSub a b d→NLe a (b+d)

theorem nleToLe {a b:Nat} (h:NLe a b) : a≤b :=
  Decidable.byContradiction (fun no=>h (fun k e=>no (Nat.le.intro e)))

theorem natSubZeroCF {x y:Nat} (h:x≤y) : x-y=0 := by
  induction x generalizing y with
  | zero=>exact Nat.zero_sub _
  | succ x ih=>cases y with
    | zero=>exact False.elim (Nat.not_succ_le_zero _ h)
    | succ y=>exact (Nat.succ_sub_succ x y).trans (ih (Nat.le_of_succ_le_succ h))

theorem undoCF (x z:Nat) : x+z-x=z := by
  induction x with
  | zero=>exact Nat.zero_add z
  | succ x ih=>exact (congrArg (fun a=>a-x.succ) (Nat.succ_add x z)).trans ((Nat.succ_sub_succ (x+z) x).trans ih)

theorem natAddSubCF {x y:Nat} (h:x≤y) : x+(y-x)=y := by
  obtain ⟨k,e⟩:=Nat.le.dest h
  have H:k=y-x:=(undoCF x k).symm.trans (congrArg (fun z=>z-x) e)
  exact (congrArg (Nat.add x) H).symm.trans e

theorem subGraphCF (a b:Nat) : NSub a b (a-b) :=
  fun no=>no (fun hb=>natAddSubCF (nleToLe hb)) (fun ha=>natSubZeroCF (nleToLe ha))

theorem subCastEqCF (a b:Nat) : Int.ofNat a-Int.ofNat b=Int.subNatNat a b := by
  cases b with
  | zero=>rw [Int.subNatNat_of_sub_eq_zero (Nat.zero_sub a)];rfl
  | succ b=>rfl

theorem natAddLeCancelCF (a b c:Nat) (h:a+b≤a+c) : b≤c := by
  induction a with
  | zero=>rw [Nat.zero_add,Nat.zero_add] at h;exact h
  | succ a ih=>rw [Nat.succ_add,Nat.succ_add] at h;exact ih (Nat.le_of_succ_le_succ h)
theorem intOfNatLeCF {a b:Nat} (h:a≤b) : Int.ofNat a≤Int.ofNat b := by
  change (Int.ofNat b-Int.ofNat a).NonNeg
  rw [subCastEqCF,Int.subNatNat_of_sub_eq_zero (natSubZeroCF h)]
  exact Int.NonNeg.mk _
theorem subCastLeCF (a b d:Nat) (h:a≤b+d) : Int.ofNat a-Int.ofNat b≤Int.ofNat d := by
  rw [subCastEqCF]
  cases Nat.le_total b a with
  | inl hb=>
    rw [Int.subNatNat_of_sub_eq_zero (natSubZeroCF hb)]
    have h2:b+(a-b)≤b+d:=(natAddSubCF hb).symm ▸ h
    exact intOfNatLeCF (natAddLeCancelCF b (a-b) d h2)
  | inr ha=>
    cases e:b-a with
    | zero=>rw [Int.subNatNat_of_sub_eq_zero e,natSubZeroCF ha];exact Int.ofNat_nonneg _
    | succ k=>
      rw [Int.subNatNat_of_sub_eq_succ e]
      change (Int.ofNat (d+k+1)).NonNeg
      exact Int.NonNeg.mk _

theorem signedTruncCF (H:TruncCert) (m n:Nat) : Int.ofNat m-Int.ofNat n≤Int.ofNat (m-n) :=
  subCastLeCF m n (m-n) (nleToLe (H m n (m-n) (subGraphCF m n)))

theorem exact_le_natCast_sub (m n:Nat) : Int.ofNat m-Int.ofNat n≤Int.ofNat (m-n) :=
  signedTruncCF (fun a b d h no=>Replay.exportedNegative (fun f _=>f a b d h no)) m n

end Peanlib.CheckedSignedTruncated
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.le_natCast_sub
  let t ← getConstInfo ``Peanlib.CheckedSignedTruncated.exact_le_natCast_sub
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "whole raw source type mismatch"
  let ax ← collectAxioms ``Peanlib.CheckedSignedTruncated.exact_le_natCast_sub
  unless ax.isEmpty do throwError "saved proof dependencies {ax}"
  logInfo "exact zero-axiom: Int.le_natCast_sub"
#print axioms Peanlib.CheckedSignedTruncated.exact_le_natCast_sub
