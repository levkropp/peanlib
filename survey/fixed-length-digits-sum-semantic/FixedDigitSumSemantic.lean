import DigitTotalExact
import ChooseGcdHost
import Lean.Elab.Command
import Mathlib.Data.Nat.Digits.Lemmas
namespace Peanlib.FixedDigitSumSemantic
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.PrimorialChooseView Peanlib.FermatPowerView Peanlib.DigitTotalHost
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384

theorem cellNative (a c i : Nat) : Cell a c i (a % modulus c i) := by
  have hp : 0 < modulus c i := Nat.succ_pos _
  intro no
  apply no ((nLtIff _ _).mpr (Nat.mod_lt a hp))
  intro deny
  apply deny (a / modulus c i)
  have h := Peanlib.Compare.splitNat hp a
  exact h.symm.trans (congrArg (fun v=>v+a % modulus c i) (Nat.mul_comm _ _))

theorem digitTableValue {b N a c : Nat} (hb : 2≤b) (h0 : Cell a c 0 0) (rec : DRec b N a c) :
    ∀ i : Nat, i<N → ∀ x : Nat, Cell a c i x → x=digitSum b i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi x hx
    cases i with
    | zero => exact (cellUnique hx h0).trans (digitSumZero b).symm
    | succ i =>
      let q := i.succ / b
      let r := i.succ % b
      let v := a % modulus c q
      have bp : 0<b := Nat.lt_of_lt_of_le (by decide : 0<2) hb
      have hr : r<b := Nat.mod_lt _ bp
      have qsmall : q < i.succ := digitDecrease hb (Nat.succ_pos i)
      have eqn : b*q+r=i.succ := Peanlib.Compare.splitNat bp _
      have veq := ih q qsmall (Nat.lt_trans qsmall hi) v (cellNative a c q)
      have e := rec q r v x ((nLtIff _ _).mpr hr) ((nLtIff _ _).mpr (eqn.symm ▸ hi))
        (cellNative a c q) (eqn.symm ▸ hx)
      exact e.trans ((congrArg (fun z=>z+r) veq).trans ((digitSumRec b q r hb hr).symm.trans (congrArg (digitSum b) eqn)))

theorem sumTableValue {b N a c d e : Nat} (hb : 2≤b) (d0 : Cell a c 0 0) (s0 : Cell d e 0 0)
    (dr : DRec b N a c) (sr : SRec N a c d e) :
    ∀ i : Nat, i≤N → ∀ z : Nat, Cell d e i z → z=prefixSum b i := by
  intro i
  induction i with
  | zero => intro _ z hz; exact cellUnique hz s0
  | succ i ih =>
    intro hi z hz
    have live : i<N := hi
    let x := a % modulus c i
    let y := d % modulus e i
    have xe := digitTableValue hb d0 dr i live x (cellNative a c i)
    have ye := ih (Nat.le_of_lt live) y (cellNative d e i)
    have zz := sr i x y z ((nLtIff _ _).mpr live) (cellNative a c i) (cellNative d e i) hz
    exact zz.trans (congrArg₂ Nat.add ye xe)

abbrev RawTotal : Prop := ∀ {b : Nat} (hb : 1<b) (l : Nat),
    (List.fixedLengthDigits hb l).sum List.sum = l * b ^ (l-1) * b.choose 2
abbrev CodedTotal : Prop := NPair ZeroLaw SuccLaw
abbrev RawTotalClean : Prop := ∀ {b : Nat} (hb : 1<b) (l : Nat),
    (List.fixedLengthDigits hb l).sum List.sum = l * Nat.pow b (l-1) * chooseNat b 2
theorem rawIdentity : RawTotalClean → RawTotalClean := id
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let raw := mkConst `Peanlib.FixedDigitSumSemantic.RawTotal
  let clean := mkConst `Peanlib.FixedDigitSumSemantic.RawTotalClean
  let .ok true := Kernel.isDefEq env {} raw clean | throwError "scalar rhs is not definitionally equal"
  for (n,t) in [(`Peanlib.FixedDigitSumSemantic.rawToClean, Expr.forallE `h raw clean .default), (`Peanlib.FixedDigitSumSemantic.cleanToRaw, Expr.forallE `h clean raw .default)] do
    addDecl (.thmDecl {name:=n,levelParams:=[],type:=t,value:=mkConst `Peanlib.FixedDigitSumSemantic.rawIdentity})

theorem rawRangeEqFixed {b : Nat} (hb : 1<b) (l : Nat) :
    rawRange b (Nat.pow b l) = (List.fixedLengthDigits hb l).sum List.sum := by
  unfold rawRange
  refine (Finset.sum_nbij (Nat.ofDigits b) (by exact (Nat.bijOn_ofDigits' hb l).1)
    (Nat.bijOn_ofDigits' hb l).2.1 (Nat.bijOn_ofDigits' hb l).2.2 fun L hL ↦ ?_).symm
  rw [Nat.sum_digits_ofDigits_eq_sum hb ((List.mem_fixedLengthDigits_iff hb).mp hL)]

abbrev RangeEquality := ∀ b n : Nat, rawRange b n = cleanRange b n
theorem cleanReflex : ∀ b n : Nat, cleanRange b n=cleanRange b n := fun _ _=>rfl
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo rr) := env.find? `Peanlib.FixedDigitSumSemantic.cleanReflex | throwError "missing clean equality"
  let ty := mkConst `Peanlib.FixedDigitSumSemantic.RangeEquality
  let .ok true := Kernel.isDefEq env {} rr.type ty | throwError "raw range is not definitionally equal"
  addDecl (.thmDecl {name:=`Peanlib.FixedDigitSumSemantic.rawRangeEqClean,levelParams:=[],type:=ty,value:=mkConst `Peanlib.FixedDigitSumSemantic.cleanReflex})

theorem referenceFromRaw (h : RawTotal) {b : Nat} (hb : 1<b) (l : Nat) :
    prefixSum b (Nat.pow b l) = l*Nat.pow b (l-1)*chooseNat b 2 := by
  rw [← rangePrefix]
  exact (rawRangeEqClean b (Nat.pow b l)).symm.trans ((rawRangeEqFixed hb l).trans (rawToClean h hb l))

theorem rawToCoded (h : RawTotal) : CodedTotal := by
  intro deny; apply deny
  · intro b N a c d e z hb d0 s0 dr sr live hz
    have ref := referenceFromRaw h ((nLeIff _ _).mp hb) 0
    have ev := sumTableValue ((nLeIff _ _).mp hb) d0 s0 dr sr 1 ((nLeIff _ _).mp live) z hz
    exact ev.trans (ref.trans (Nat.zero_mul _))
  · intro b N a c d e L U z k hb d0 s0 dr sr hp live hz hk
    have up := Peanlib.ChooseGcdHost.powValue hp
    have ck := Peanlib.ChooseGcdHost.chooseValue hk
    subst U; subst k
    have ref := referenceFromRaw h ((nLeIff _ _).mp hb) L.succ
    have ev:=sumTableValue ((nLeIff _ _).mp hb) d0 s0 dr sr _ ((nLeIff _ _).mp live) z hz
    exact ev.trans ref

theorem codedToRaw (h : CodedTotal) : RawTotal := by
  apply cleanToRaw
  intro b hb l
  have laws : Bundle := fun reject => Peanlib.DigitTotalExact.laws (fun append _=>reject append h)
  have ref := exactFrom laws hb l
  exact (rawRangeEqFixed hb l).symm.trans ((rawRangeEqClean b (Nat.pow b l)).trans ref)

theorem closedSemanticEquivalence : RawTotal ↔ CodedTotal := ⟨rawToCoded,codedToRaw⟩

theorem codedTarget : CodedTotal := by
  intro deny
  exact Peanlib.DigitTotalExact.laws (fun _ h=>h deny)
#print axioms Peanlib.FixedDigitSumSemantic.rawToCoded
#print axioms Peanlib.FixedDigitSumSemantic.codedToRaw
#print axioms Peanlib.FixedDigitSumSemantic.closedSemanticEquivalence
#print axioms Peanlib.FixedDigitSumSemantic.codedTarget
end Peanlib.FixedDigitSumSemantic
