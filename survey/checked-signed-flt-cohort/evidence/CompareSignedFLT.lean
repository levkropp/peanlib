import SignedFLT
import Lean.Util.CollectAxioms
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  for (source,proof) in [(`ZMod.pow_card,`Peanlib.SignedFLT.zmod_flt),(`ZMod.pow_card_sub_one_eq_one,`Peanlib.SignedFLT.zmod_flt_one),(`ZMod.pow_card_sub_one,`Peanlib.SignedFLT.zmod_flt_cond),(`ZMod.pow_card_pow,`Peanlib.SignedFLT.zmod_flt_iter),(`Int.ModEq.pow_prime_eq_self,`Peanlib.SignedFLT.int_flt),(`Int.prime_dvd_pow_self_sub,`Peanlib.SignedFLT.int_flt_dvd),(`Int.ModEq.pow_card_sub_one_eq_one,`Peanlib.SignedFLT.int_flt_one),(`Int.ModEq.pow_eq_pow,`Peanlib.SignedFLT.int_flt_period),(`Int.prime_dvd_pow_sub_one,`Peanlib.SignedFLT.int_flt_one_dvd)] do
    let some (.thmInfo raw) := env.find? source | throwError "source missing {source}"
    let some (.thmInfo clean) := env.find? proof | throwError "proof missing {proof}"
    let ax ← collectAxioms proof
    unless ax.isEmpty do logInfo m!"FAILED_AX {source}: {ax}"; continue
    let .ok true := Kernel.isDefEq env {} raw.type clean.type | logInfo m!"FAILED_DEF_EQ {source}\nraw: {raw.type}\nclean: {clean.type}"; continue
    let mut deps : Array Name := #[]
    for c in raw.type.getUsedConstants do
      for ax in ← collectAxioms c do
        unless deps.contains ax do deps:=deps.push ax
    logInfo m!"EXACT_OK {source} {proof} RAW_DEPS {deps}"
    logInfo m!"NORMALIZED_TYPE {source} {clean.type}"
