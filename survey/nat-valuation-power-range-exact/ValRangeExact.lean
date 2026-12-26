import Replay
import ValRangeHost
namespace Peanlib.ValRangeExact
open Peanlib.ValRange
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Replay.exportedNegative | throwError "missing PA export"
  let ty := mkConst `Peanlib.ValRange.Bundle
  let .ok true := Kernel.isDefEq env {} raw.type ty | throwError "full valuation range PA bundle mismatch"
  addDecl (.thmDecl {name:=`Peanlib.ValRangeExact.laws,levelParams:=[],type:=ty,value:=mkConst `Replay.exportedNegative})


theorem dvdOne {p n : Nat} (h : 1≤Peanlib.ValuationView.padicValNat p n) : p∣n := dvdOneOf laws h
theorem range {p n : Nat} (h : n≠0) : ∀ ⦃t⦄, t∈powList p n → t∈divList n := powRangeOf laws h
theorem rangePos {p n : Nat} [Fact (Peanlib.MathlibView.prime p)] : ∀ ⦃t⦄, t∈powListPos p n → t∈(divList n).erase 1 := powRangePosOf laws
end Peanlib.ValRangeExact
#print axioms Peanlib.ValRangeExact.dvdOne
#print axioms Peanlib.ValRangeExact.range
#print axioms Peanlib.ValRangeExact.rangePos
