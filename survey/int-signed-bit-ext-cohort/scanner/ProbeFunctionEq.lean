import IntBitExtSupport
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for n in [`Int.bitwise_or,`Int.bitwise_and,`Int.bitwise_diff,`Int.bitwise_xor] do
    let some (.thmInfo t) := env.find? n | throwError "source missing"
    let a:=t.type.getAppArgs
    let .ok same := Kernel.isDefEq env {} a[1]! a[2]! | throwError "kernel check failed"
    logInfo m!"function sides kernel defeq {n}: {same}"
