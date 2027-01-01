import RatSignedFractionAddSupport
import RatPowerSupport
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Lean.Util.CollectAxioms
namespace RatFiniteGap
open Peanlib.RatCoreBridge Peanlib.RatProductBridge Peanlib.RatDivisionBridge Peanlib.RatAdditionBridge Peanlib.RatPowerSupport Peanlib.RatOrderBridge Peanlib.RatSignedNormalizeBridge
set_option maxHeartbeats 1000000
def cleanAbs (q : Rat) : Rat :=
  if rle q (rneg q) then rneg q else q
abbrev cleanPred (ac : AddCert) (pc : ProductCert) (pw : PowCert) (a b : Rat) : Prop :=
  rlt (cleanAbs (rsub ac a b)) (rdiv pc rone (rpow pw (rnat b.den) 2))
theorem absFields (q : Rat) : (cleanAbs q).num = Int.ofNat q.num.natAbs ∧ (cleanAbs q).den = q.den := by
  unfold cleanAbs
  split
  · rename_i h
    refine ⟨?_, rfl⟩
    change Int.neg q.num = Int.ofNat q.num.natAbs
    cases hn : q.num with
    | negSucc n => rfl
    | ofNat n =>
      cases n with
      | zero => rfl
      | succ n =>
        have H := (ratLeCross q (rneg q)).mp h
        change ipos q.num*q.den + ineg (Int.neg q.num)*q.den ≤ ineg q.num*q.den + ipos (Int.neg q.num)*q.den at H
        rw [hn] at H
        change (n+1)*q.den+(n+1)*q.den ≤ 0*q.den+0*q.den at H
        rw [Nat.zero_mul,Nat.zero_add] at H
        exact False.elim (Nat.not_lt_zero 0 (Nat.lt_of_lt_of_le (Nat.add_pos_left (Nat.mul_pos (Nat.succ_pos n) (denPos q)) _) H))
  · rename_i h
    refine ⟨?_, rfl⟩
    cases hn : q.num with
    | ofNat n => rfl
    | negSucc n =>
      apply False.elim (h ?_)
      apply (ratLeCross q (rneg q)).mpr
      change ipos q.num*q.den + ineg (Int.neg q.num)*q.den ≤ ineg q.num*q.den + ipos (Int.neg q.num)*q.den
      rw [hn]
      change 0*q.den+0*q.den ≤ (n+1)*q.den+(n+1)*q.den
      rw [Nat.zero_mul,Nat.zero_add]
      exact Nat.zero_le _
theorem powNat (pw : PowCert) (n : Nat) : rpow pw (rnat n) 2 = rnat (n*n) := by
  apply ratFields
  · change Int.ofNat (Nat.pow n 2) = Int.ofNat (n*n)
    exact congrArg Int.ofNat (by change (1*n)*n=n*n; rw [Nat.one_mul])
  · rfl
theorem rightFields (pc : ProductCert) (pw : PowCert) (b : Rat) :
    (rdiv pc rone (rpow pw (rnat b.den) 2)).num = Int.ofNat 1 ∧
    (rdiv pc rone (rpow pw (rnat b.den) 2)).den = b.den*b.den := by
  rw [powNat]
  let n := b.den*b.den
  have hn : 0 < n := Nat.mul_pos (denPos b) (denPos b)
  have hp : 0 < Int.ofNat n := by
    cases e : n with
    | zero => exact False.elim (Nat.not_lt_zero 0 (e ▸ hn))
    | succ k => exact intNatPos k
  obtain ⟨h1,h2⟩ := divReduced pc (Int.ofNat 1) (Int.ofNat n) hp (coprimeSwap (gcdOne n))
  exact ⟨h1, Int.ofNat.inj h2⟩

theorem cleanGap (ac : AddCert) (pc : ProductCert) (pw : PowCert) (a b : Rat) :
    cleanPred ac pc pw a b ↔ (rawSubNum a b).natAbs*b.den < a.den := by
  let x := rsub ac a b
  let y := rdiv pc rone (rpow pw (rnat b.den) 2)
  have h1 := absFields x
  have h2 := rightFields pc pw b
  change rlt (cleanAbs x) y ↔ _
  apply (ratLtCross (cleanAbs x) y).trans
  unfold crossLeft crossRight
  rw [h1.1,h1.2,h2.1,h2.2]
  change x.num.natAbs*(b.den*b.den)+0*x.den < 0*(b.den*b.den)+1*x.den ↔ _
  have z1 : x.num.natAbs*(b.den*b.den)+0*x.den = x.num.natAbs*(b.den*b.den) :=
    (congrArg (fun z => x.num.natAbs*(b.den*b.den)+z) (Nat.zero_mul x.den)).trans (Nat.add_zero _)
  have z2 : 0*(b.den*b.den)+1*x.den = x.den :=
    (congrArg (fun z => z+1*x.den) (Nat.zero_mul _)).trans ((Nat.zero_add _).trans (Nat.one_mul _))
  rw [z1,z2]
  have H := congrArg Int.natAbs (subCross ac a b)
  rw [absMul,absMul,absMul] at H
  change x.num.natAbs*a.den*b.den=(rawSubNum a b).natAbs*x.den at H
  have L : (x.num.natAbs*(b.den*b.den))*a.den = x.den*((rawSubNum a b).natAbs*b.den) := calc
    _ = x.num.natAbs*((b.den*b.den)*a.den) := Peanlib.Compare.mulAssoc _ _ _
    _ = x.num.natAbs*(a.den*(b.den*b.den)) := congrArg (Nat.mul x.num.natAbs) (Nat.mul_comm _ _)
    _ = x.num.natAbs*((a.den*b.den)*b.den) := congrArg (Nat.mul x.num.natAbs) (Peanlib.Compare.mulAssoc _ _ _).symm
    _ = (x.num.natAbs*(a.den*b.den))*b.den := (Peanlib.Compare.mulAssoc _ _ _).symm
    _ = ((x.num.natAbs*a.den)*b.den)*b.den := congrArg (fun z => z*b.den) (Peanlib.Compare.mulAssoc _ _ _).symm
    _ = _ := by rw [H, Nat.mul_comm (rawSubNum a b).natAbs x.den, Peanlib.Compare.mulAssoc]
  constructor
  · intro h
    have hh := Nat.mul_lt_mul_of_pos_right h (denPos a)
    rw [L] at hh
    exact Nat.lt_of_not_ge (fun hle => Nat.not_lt_of_ge (Nat.mul_le_mul_left _ hle) hh)
  · intro h
    have hh := Nat.mul_lt_mul_of_pos_left h (denPos x)
    rw [← L] at hh
    exact Nat.lt_of_not_ge (fun hle => Nat.not_lt_of_ge (Nat.mul_le_mul_right _ hle) hh)
#print axioms absFields
#print axioms powNat
#print axioms rightFields
#print axioms cleanGap
end RatFiniteGap

open Lean Elab Command in
run_cmd liftTermElabM do
  let ci ← getConstInfo `RatFiniteGap.cleanGap
  for c in (ci.value? (allowOpaque := true)).get!.getUsedConstants do
    let ax ← collectAxioms c
    unless ax.isEmpty do IO.println s!"{c}: {ax.toList}"

