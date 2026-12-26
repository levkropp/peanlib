import Lean
open Lean
def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let roots := args.toArray.map fun s => ({module := s.toName} : Import)
  let env ← importModules roots {} 0
  for m in env.header.moduleNames do
    IO.println s!"{m}\t{← findOLean m}"
  return 0