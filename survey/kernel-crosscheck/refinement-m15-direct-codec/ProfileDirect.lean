import SharedEmitter
import AuthorizedCarryTarget
open Lean Peanis PAData
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
def label : Expr → String
  | .app .. => "app"
  | .const .. => "const"
  | .lit (.natVal _) => "nat"
  | .lit (.strVal _) => "str"
  | .bvar .. => "bvar"
  | .fvar .. => "fvar"
  | .mvar .. => "mvar"
  | .sort .. => "sort"
  | .lam .. => "lam"
  | .forallE .. => "pi"
  | .letE .. => "let"
  | .mdata .. => "mdata"
  | .proj .. => "proj"
def profile (root : Expr) : IO Unit := do
  let mut seen : Std.HashSet Expr := {}
  let mut todo := #[root]
  let mut kinds : Std.HashMap String Nat := {}
  let mut names : Std.HashMap (Name × List Level) Nat := {}
  while !todo.isEmpty do
    let e := todo.back!
    todo := todo.pop
    if !seen.contains e then
      seen := seen.insert e
      let k := label e
      kinds := kinds.insert k (kinds.getD k 0 + 1)
      match e with
      | .app f a => todo := (todo.push f).push a
      | .const n ls => names := names.insert (n,ls) (names.getD (n,ls) 0 + 1)
      | .lam _ t b _ | .forallE _ t b _ => todo := (todo.push t).push b
      | .letE _ t v b _ => todo := ((todo.push t).push v).push b
      | .mdata _ e | .proj _ _ e => todo := todo.push e
      | _ => pure ()
  IO.println s!"nodes={seen.size} kinds={kinds.toList}"
  for ((n,ls),v) in names.toList do
    IO.println s!"constant {n} universes={repr ls} distinct={v}"
run_cmd do
  let input ← IO.FS.readFile "candidate.stream"
  let .ok parsed := parseStream input | throwError "invalid candidate"
  let .some expected := AuthorizedCarryTarget.expectedTarget | throwError "missing expected"
  let .some root := selectRoots parsed.nodes parsed.targetId parsed.certId | throwError "invalid roots"
  unless root.target == expected do throwError "wrong target"
  let .some ((ty,proof),n) := SharedDirect.run expected root.certificate | throwError "emitter rejected"
  IO.println s!"emitter cache={n}"
  IO.println "TYPE"
  profile ty
  IO.println "VALUE"
  profile proof

