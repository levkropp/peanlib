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
private partial def form (a : Expr) (vs : Array Expr) : MetaM (Option (Json × Json)) := do
  let e := a.consumeMData
  let (op,xs) := e.getAppFnArgs
  if let .forallE _ t b _ := e then
    if nat t || isFin t then
      return ← withLocalDeclD `k t fun x => do
        let next := vs.push x
        let some (g,c) ← form (b.instantiate1 x) next | return none
        if isFin t then
          let some bound ← term t.getAppArgs[0]! next | return none
          return some (app "all" #[app "imp" #[app "lt" #[app "v" #[toJson (0:Nat)],bound],g]],app "forallFin" #[c])
        return some (app "all" #[g],app "forallNat" #[c])
    if !(b.hasLooseBVar 0) then
      let some (l,lc) ← form t vs | return none
      let some (r,rc) ← form (b.lowerLooseBVars 1 1) vs | return none
      return some (app "imp" #[l,r],app "imp" #[lc,rc])
  if op == `Nonempty && xs.size == 1 && isFin xs[0]! then
    return ← withLocalDeclD `k xs[0]! fun x => do
      let some n ← term xs[0]!.getAppArgs[0]! (vs.push x) | return none
      let v := app "v" #[toJson (0:Nat)]
      return some (app "ex" #[app "and" #[app "lt" #[v,n],app "=" #[v,v]]], .str "nonemptyFin")
  if op == `Exists && xs.size == 2 && (nat xs[0]! || isFin xs[0]!) then
    let t := xs[0]!
    return ← withLocalDeclD `k t fun x => do
      let next := vs.push x
      let b ← match xs[1]!.consumeMData with
        | .lam _ _ b _ => pure (b.instantiate1 x)
        | _ => whnf (mkApp xs[1]! x)
      let some (g,c) ← form b next | return none
      if isFin t then
        let some bound ← term t.getAppArgs[0]! next | return none
        return some (app "ex" #[app "and" #[app "lt" #[app "v" #[toJson (0:Nat)],bound],g]],app "existsFin" #[c])
      return some (app "ex" #[g],app "existsNat" #[c])

  if op == `False then return some (app "bot" #[], .str "id")
  if op == `True then return some (app "true" #[], .str "true")
  if op == `Not || op == `Ne then
    let inner ← if op == `Ne && xs.size == 3 then pure (mkApp3 (mkConst `Eq [← getLevel xs[0]!]) xs[0]! xs[1]! xs[2]!) else if op == `Not && xs.size == 1 then pure xs[0]! else return none
    let some (f,c) ← form inner vs | return none
    if let .arr a := f then
      if a.size == 3 && a[0]! == .str "le" then return some (app "lt" #[a[2]!,a[1]!], .str "notLe")
      if a.size == 3 && a[0]! == .str "lt" then return some (app "le" #[a[2]!,a[1]!], .str "notLt")
    return some (app "not" #[f], app "not" #[c])
  if xs.size == 2 && (op == `Iff || op == `And || op == `Or) then
    let some (l,lc) ← form xs[0]! vs | return none
    let some (r,rc) ← form xs[1]! vs | return none
    let tag := if op == `Iff then "iff" else if op == `And then "and" else "or"
    return some (app tag #[l,r],app tag #[lc,rc])
  if let some (f,c) ← atom e vs then return some (f,.str (if c then "finEq" else "id"))
  return none

private partial def premise (p : Expr) (a : String) (vs : Array Expr) : MetaM (Option (Array (Json × Json × String))) := do
  let (op,xs) := p.getAppFnArgs
  if op == `And && xs.size == 2 then
    let some l ← premise xs[0]! ("("++a++").1") vs | return none
    let some r ← premise xs[1]! ("("++a++").2") vs | return none
    return some (l++r)
  let some (f,c) ← form p vs | return none
  return some #[(f,c,a)]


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
      else if ty.getAppFn.isConstOf `NeZero && ty.getAppArgs.size == 2 && nat ty.getAppArgs[0]! then
        let p ← mkAppM `LT.lt #[mkNatLit 0,ty.getAppArgs[1]!]
        conditions := conditions.push (p,"(Nat.pos_of_ne_zero "++b++".ne)")
      else if ty.getAppFn.isConstOf `Fact && ty.getAppArgs.size == 1 then
        conditions := conditions.push (ty.getAppArgs[0]!,b++".out")
      else if ← isProp ty then
        conditions := conditions.push (ty,b)
      else return none
    let mut hs := #[]
    let mut bridges : Array (Json × String) := #[]
    for (p,a) in conditions do
      let some ps ← premise p a vs | return none
      for (j,c,n) in ps do
        hs := hs.push j
        bridges := bridges.push (c,n)
    let some (g,conversion) ← form target vs | return none
    let mut goal := g
    for p in hs.reverse do goal := app "imp" #[p,goal]
    for _ in vs do goal := app "all" #[goal]
    return some (toJson (name.toString,typ.pretty,binders,args,goal,conversion,bridges))
set_option maxHeartbeats 0 in
set_option pp.fullNames true in
set_option pp.universes false in
run_cmd liftTermElabM do
  let env ← getEnv
  let out ← IO.FS.Handle.mk ".work/fin-bounded3/candidates.ndjson" .write
  let mut n := 0
  for line in ← IO.FS.lines ".work/fin-bounded3/names.txt" do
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






