import Mathlib
open Lean Meta Elab Command
namespace FinLinear
private def app (op : String) (xs : Array Json) : Json := .arr (#[.str op] ++ xs)
private def isFin (e : Expr) : Bool := e.getAppFn.isConstOf `Fin
private def num (n : Nat) := app "num" #[.str (toString n)]
private def nat (e : Expr) : Bool := e.isConstOf `Nat
private def var (x : Expr) (vs : Array Expr) : Option Json := do
  let i ← vs.findIdx? (· == x)
  return app "v" #[toJson (vs.size-1-i)]
private partial def term (a : Expr) (vs : Array Expr) (fuel : Nat := 30) : MetaM (Option Json) := do
  if fuel == 0 then return none
  let e := a.consumeMData
  if let some v := var e vs then return some v
  if let some n := e.rawNatLit? then return some (num n)
  let (op,xs) := e.getAppFnArgs
  if op == `Nat.zero then return some (num 0)
  if op == `OfNat.ofNat && xs.size == 3 && nat xs[0]! then
    if let some n := xs[1]!.rawNatLit? then return some (num n)
  if op == `Fin.val && xs.size == 2 then
    if let some v := var xs[1]! vs then return some v
  if let .proj `Fin 0 x := e then
    if let some v := var x vs then return some v
  let bin := if op == `Nat.add || (op == `HAdd.hAdd && xs.size == 6 && nat xs[0]!) then "+" else if op == `Nat.mul || (op == `HMul.hMul && xs.size == 6 && nat xs[0]!) then "*" else ""
  if !bin.isEmpty && xs.size >= 2 then
    let l ← term xs[xs.size-2]! vs (fuel-1)
    let r ← term xs[xs.size-1]! vs (fuel-1)
    return do return app bin #[←l, ←r]
  if op == `Nat.succ && xs.size == 1 then
    let t ← term xs[0]! vs (fuel-1)
    return do return app "s" #[←t]
  let w ← withTransparency .all (whnf e)
  if w == e then return none
  term w vs (fuel-1)
private def atom (e : Expr) (vs : Array Expr) : MetaM (Option (Json × Bool)) := do
  let (op,xs) := e.consumeMData.getAppFnArgs
  let tag := if op == `Eq then "=" else if op == `LE.le || op == `Nat.le then "le" else if op == `LT.lt || op == `Nat.lt then "lt" else ""
  if tag.isEmpty || xs.size < 2 then return none
  let l := xs[xs.size-2]!
  let r := xs[xs.size-1]!
  let ty ← inferType l
  let f := isFin ty
  if !(nat ty || f) then return none
  let l ← if f then mkAppM `Fin.val #[l] else pure l
  let r ← if f then mkAppM `Fin.val #[r] else pure r
  let a ← term l vs
  let b ← term r vs
  return do return (app tag #[←a, ←b], f && tag == "=")
private def scan (name : Name) : MetaM (Option Json) := do
  let ci ← getConstInfo name
  if !ci.levelParams.isEmpty then return none
  let typ ← ppExpr ci.type
  forallTelescope ci.type fun xs target => do
    let mut vs := #[]
    let mut conditions : Array (Expr × String) := #[]
    let mut args : Array String := #[]
    let mut binders : Array String := #[]
    for x in xs do
      let ty ← inferType x
      let b := "x" ++ toString binders.size
      binders := binders.push b
      if nat ty then
        vs := vs.push x
        args := args.push b
      else if isFin ty then
        vs := vs.push x
        args := args.push (b++".val")
        let p ← mkAppM `Fin.val #[x]
        let p ← mkAppM `LT.lt #[p,ty.getAppArgs[0]!]
        conditions := conditions.push (p,b++".isLt")
      else if ← isProp ty then
        conditions := conditions.push (ty,b)
      else return none
    let mut hs := #[]
    for (p,a) in conditions do
      let some (j,f) ← atom p vs | return none
      hs := hs.push j
      args := args.push (if f then "(congrArg Fin.val "++a++")" else a)
    let some (g,finEq) ← atom target vs | return none
    let mut goal := g
    for p in hs.reverse do goal := app "imp" #[p,goal]
    for _ in vs do goal := app "all" #[goal]
    return some (toJson (name.toString,typ.pretty,binders,args,goal,finEq))
set_option maxHeartbeats 0 in
set_option pp.fullNames true in
set_option pp.universes false in
run_cmd liftTermElabM do
  let env ← getEnv
  let out ← IO.FS.Handle.mk ".work/fin-linear-stage/candidates.ndjson" .write
  let mut n := 0
  for line in ← IO.FS.lines ".work/fin-linear-stage/names.txt" do
    let name := line.toName
    let some ci := env.find? name | continue
    if let .thmInfo _ := ci then
      try
        if let some row ← scan name then
          out.putStrLn row.compress
          n := n+1
      catch _ => pure ()
  out.flush
  IO.println s!"{n} eligible rows"
end FinLinear




