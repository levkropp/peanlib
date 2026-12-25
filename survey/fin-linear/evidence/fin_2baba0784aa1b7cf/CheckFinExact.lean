import FinExact
open Lean Elab Command
run_cmd liftTermElabM do
  let pairs : Array (Name × Name × Name) := #[(`untopD_coe_enat,`Peanlib.FinLinear.exact_1,`Peanlib.FinLinear.checked_1),(`ENat.toNat_natCast,`Peanlib.FinLinear.exact_3,`Peanlib.FinLinear.checked_3),(`Nat.cast_id,`Peanlib.FinLinear.exact_4,`Peanlib.FinLinear.checked_4),(`Nat.natPred_succPNat,`Peanlib.FinLinear.exact_8,`Peanlib.FinLinear.checked_8),(`Stream'.get_nats,`Peanlib.FinLinear.exact_9,`Peanlib.FinLinear.checked_9),(`Encodable.encode_nat,`Peanlib.FinLinear.exact_11,`Peanlib.FinLinear.checked_11)]
  for (src, exact, checked) in pairs do
    let env ← getEnv
    let some info := env.find? src | throwError "source missing"
    addDecl (.thmDecl {name := checked, levelParams := info.levelParams, type := info.type, value := .const exact []})
#print axioms Peanlib.FinLinear.checked_1
#print axioms Peanlib.FinLinear.checked_3
#print axioms Peanlib.FinLinear.checked_4
#print axioms Peanlib.FinLinear.checked_8
#print axioms Peanlib.FinLinear.checked_9
#print axioms Peanlib.FinLinear.checked_11
