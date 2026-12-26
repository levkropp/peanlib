import Replay
import PrimeNthNative
import Lean.Elab.Command
namespace Peanlib.PrimeNthConstantsSemantic
open Peanlib.Compare Peanlib.PrimeNthNative Peanlib.ValuationView
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384

abbrev ConstantGraphs := nPair (Nth 0 2) (nPair (Nth 1 3) (nPair (Nth 2 5) (nPair (Nth 3 7) (Nth 4 11))))
abbrev Extended := nPair Bundle ConstantGraphs
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Replay.exportedNegative | throwError "missing PA export"
  let ty := mkConst `Peanlib.PrimeNthConstantsSemantic.Extended
  let .ok true := Kernel.isDefEq env {} raw.type ty | throwError "prime nth PA bundle mismatch"
  addDecl (.thmDecl {name:=`Peanlib.PrimeNthConstantsSemantic.allLaws,levelParams:=[],type:=ty,value:=mkConst `Replay.exportedNegative})

theorem laws : Bundle := fun no=>allLaws (fun l _=>l no)
theorem constants : ConstantGraphs := fun no=>allLaws (fun _ c=>c no)

abbrev RawBelowEq := ∀ n : Nat, Nat.primeCounting' n = Peanlib.PrimeCountingView.countBelow n
theorem cleanCountRefl : ∀ n : Nat, Peanlib.PrimeCountingView.countBelow n=Peanlib.PrimeCountingView.countBelow n :=
  fun _=>rfl
abbrev RawPrimeEquiv := ∀ n:Nat, Nat.Prime n↔Peanlib.MathlibView.prime n
theorem cleanPrimeRefl : ∀ n:Nat, Peanlib.MathlibView.prime n↔Peanlib.MathlibView.prime n := fun _=>Iff.rfl
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  for (clean,raw,out) in [(`Peanlib.PrimeNthConstantsSemantic.cleanCountRefl,`Peanlib.PrimeNthConstantsSemantic.RawBelowEq,`Peanlib.PrimeNthConstantsSemantic.rawToCleanCount),(`Peanlib.PrimeNthConstantsSemantic.cleanPrimeRefl,`Peanlib.PrimeNthConstantsSemantic.RawPrimeEquiv,`Peanlib.PrimeNthConstantsSemantic.rawToCleanPrime)] do
    let some (.thmInfo h) := env.find? clean | throwError "missing clean reflexivity"
    let t := mkConst raw
    let .ok true := Kernel.isDefEq env {} h.type t | throwError "raw prime/count interpretation mismatch"
    addDecl (.thmDecl {name:=out,levelParams:=[],type:=t,value:=mkConst clean})

theorem actualCountEq (n : Nat) : Nat.primeCounting' n = countBelow n :=
  (rawToCleanCount n).trans (Peanlib.PrimeCountingView.countBelowEq n)
theorem actualPrimePA (n : Nat) : Nat.Prime n ↔ nPrime n :=
  (rawToCleanPrime n).trans ((Peanlib.MathlibView.primeIff n).symm.trans (nPrimeIff n).symm)

-- The actual noncomputable nth is represented through the generic native
-- infinite-order enumeration laws, not any named PrimeCounting headline.
theorem rawNthGraph (n : Nat) : Nth n (Nat.nth Nat.Prime n) := by
  let p := Nat.nth Nat.Prime n
  have hp : Nat.Prime p := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n
  have hc : Nat.primeCounting' p=n := Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime n
  apply charReverse laws
  intro deny
  exact deny ((actualPrimePA p).mp hp)
    ((nPrimeBelowIff (countTotal laws) p n).mpr (hc.symm.trans (actualCountEq p)))

theorem representedNth {n p : Nat} (h : Nth n p) : p=Nat.nth Nat.Prime n :=
  nthUnique laws h (rawNthGraph n)


 theorem graph0 : Nth 0 2 := by
  intro deny; apply constants
  intro c _; exact c deny

abbrev Raw0 : Prop := Nat.nth Nat.Prime 0 = 2
abbrev Coded0 : Prop := Nth 0 2
theorem raw0ToCoded (h : Raw0) : Coded0 := Eq.mp (congrArg (Nth 0) h) (rawNthGraph 0)
theorem coded0ToRaw (h : Coded0) : Raw0 := (representedNth h).symm
theorem equivalence0 : Raw0↔Coded0 := ⟨raw0ToCoded,coded0ToRaw⟩
theorem codedTarget0 : Coded0 := graph0

 theorem graph1 : Nth 1 3 := by
  intro deny; apply constants
  intro _ rest; apply rest
  intro c _; exact c deny

abbrev Raw1 : Prop := Nat.nth Nat.Prime 1 = 3
abbrev Coded1 : Prop := Nth 1 3
theorem raw1ToCoded (h : Raw1) : Coded1 := Eq.mp (congrArg (Nth 1) h) (rawNthGraph 1)
theorem coded1ToRaw (h : Coded1) : Raw1 := (representedNth h).symm
theorem equivalence1 : Raw1↔Coded1 := ⟨raw1ToCoded,coded1ToRaw⟩
theorem codedTarget1 : Coded1 := graph1

 theorem graph2 : Nth 2 5 := by
  intro deny; apply constants
  intro _ rest; apply rest
  intro _ rest; apply rest
  intro c _; exact c deny

abbrev Raw2 : Prop := Nat.nth Nat.Prime 2 = 5
abbrev Coded2 : Prop := Nth 2 5
theorem raw2ToCoded (h : Raw2) : Coded2 := Eq.mp (congrArg (Nth 2) h) (rawNthGraph 2)
theorem coded2ToRaw (h : Coded2) : Raw2 := (representedNth h).symm
theorem equivalence2 : Raw2↔Coded2 := ⟨raw2ToCoded,coded2ToRaw⟩
theorem codedTarget2 : Coded2 := graph2

 theorem graph3 : Nth 3 7 := by
  intro deny; apply constants
  intro _ rest; apply rest
  intro _ rest; apply rest
  intro _ rest; apply rest
  intro c _; exact c deny

abbrev Raw3 : Prop := Nat.nth Nat.Prime 3 = 7
abbrev Coded3 : Prop := Nth 3 7
theorem raw3ToCoded (h : Raw3) : Coded3 := Eq.mp (congrArg (Nth 3) h) (rawNthGraph 3)
theorem coded3ToRaw (h : Coded3) : Raw3 := (representedNth h).symm
theorem equivalence3 : Raw3↔Coded3 := ⟨raw3ToCoded,coded3ToRaw⟩
theorem codedTarget3 : Coded3 := graph3

 theorem graph4 : Nth 4 11 := by
  intro deny; apply constants
  intro _ rest; apply rest
  intro _ rest; apply rest
  intro _ rest; apply rest
  intro _ c; exact c deny

abbrev Raw4 : Prop := Nat.nth Nat.Prime 4 = 11
abbrev Coded4 : Prop := Nth 4 11
theorem raw4ToCoded (h : Raw4) : Coded4 := Eq.mp (congrArg (Nth 4) h) (rawNthGraph 4)
theorem coded4ToRaw (h : Coded4) : Raw4 := (representedNth h).symm
theorem equivalence4 : Raw4↔Coded4 := ⟨raw4ToCoded,coded4ToRaw⟩
theorem codedTarget4 : Coded4 := graph4

end Peanlib.PrimeNthConstantsSemantic
#print axioms Peanlib.PrimeNthConstantsSemantic.raw0ToCoded
#print axioms Peanlib.PrimeNthConstantsSemantic.coded0ToRaw
#print axioms Peanlib.PrimeNthConstantsSemantic.equivalence0
#print axioms Peanlib.PrimeNthConstantsSemantic.codedTarget0
#print axioms Peanlib.PrimeNthConstantsSemantic.raw1ToCoded
#print axioms Peanlib.PrimeNthConstantsSemantic.coded1ToRaw
#print axioms Peanlib.PrimeNthConstantsSemantic.equivalence1
#print axioms Peanlib.PrimeNthConstantsSemantic.codedTarget1
#print axioms Peanlib.PrimeNthConstantsSemantic.raw2ToCoded
#print axioms Peanlib.PrimeNthConstantsSemantic.coded2ToRaw
#print axioms Peanlib.PrimeNthConstantsSemantic.equivalence2
#print axioms Peanlib.PrimeNthConstantsSemantic.codedTarget2
#print axioms Peanlib.PrimeNthConstantsSemantic.raw3ToCoded
#print axioms Peanlib.PrimeNthConstantsSemantic.coded3ToRaw
#print axioms Peanlib.PrimeNthConstantsSemantic.equivalence3
#print axioms Peanlib.PrimeNthConstantsSemantic.codedTarget3
#print axioms Peanlib.PrimeNthConstantsSemantic.raw4ToCoded
#print axioms Peanlib.PrimeNthConstantsSemantic.coded4ToRaw
#print axioms Peanlib.PrimeNthConstantsSemantic.equivalence4
#print axioms Peanlib.PrimeNthConstantsSemantic.codedTarget4
