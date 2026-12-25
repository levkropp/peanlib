import Mathlib
open Lean Meta Elab Command
namespace FinLinear
private def app (op : String) (xs : Array Json) : Json := .arr (#[.str op] ++ xs)
private def isFin (e : Expr) : Bool := e.getAppFn.isConstOf `Fin
private def num (n : Nat) := app "num" #[.str (toString n)]
private def nat (e : Expr) : Bool := e.isConstOf `Nat
private def bool (e : Expr) : Bool := e.isConstOf `Bool
private def var (x : Expr) (vs : Array Expr) : Option Json := do
  let i ← vs.findIdx? (· == x)
  return app "v" #[toJson (vs.size-1-i)]
private partial def term (a : Expr) (vs : Array Expr) (fuel : Nat := 30) : MetaM (Option Json) := do
  if fuel == 0 then return none
  let e := a.consumeMData.headBeta
  if let some v := var e vs then return some v
  if let some n := e.rawNatLit? then return some (num n)
  let (op,xs) := e.getAppFnArgs
  if op == `Bool.false then return some (app "boolLit" #[.str "0"])
  if op == `Bool.true then return some (app "boolLit" #[.str "1"])
  if op == `Bool.toNat && xs.size == 1 then
    let x ← term xs[0]! vs (fuel-1)
    return do return app "boolNat" #[←x]
  if op == `Nat.bit && xs.size == 2 then
    let b ← term xs[0]! vs (fuel-1)
    let x ← term xs[1]! vs (fuel-1)
    return do return app "bit" #[←b,←x]
  if [`Nat.bodd,`Nat.div2,`Nat.size].contains op && xs.size == 1 then
    let x ← term xs[0]! vs (fuel-1)
    let tag := if op == `Nat.bodd then "bodd" else if op == `Nat.div2 then "div2" else "size"
    return do return app tag #[←x]
  if [`HShiftRight.hShiftRight,`HShiftLeft.hShiftLeft].contains op && xs.size >= 4 && nat xs[0]! then
    let x ← term xs[xs.size-2]! vs (fuel-1)
    let y ← term xs[xs.size-1]! vs (fuel-1)
    return do return app (if op == `HShiftRight.hShiftRight then "shiftRight" else "shiftLeft") #[←x,←y]
  if [`Nat.shiftRight,`Nat.shiftLeft,`Nat.testBit,`Bool.and,`Bool.or,`Bool.xor].contains op && xs.size == 2 then
    let x ← term xs[0]! vs (fuel-1)
    let y ← term xs[1]! vs (fuel-1)
    let tag := if op == `Nat.shiftRight then "shiftRight" else if op == `Nat.shiftLeft then "shiftLeft" else if op == `Nat.testBit then "testBit" else if op == `Bool.and then "boolAnd" else if op == `Bool.or then "boolOr" else "boolXor"
    return do return app tag #[←x,←y]
  if op == `Bool.not && xs.size == 1 then
    let x ← term xs[0]! vs (fuel-1)
    return do return app "boolNot" #[←x]
  if op == `Nat.shiftLeft' && xs.size == 3 then
    let b ← term xs[0]! vs (fuel-1)
    let n ← term xs[1]! vs (fuel-1)
    let k ← term xs[2]! vs (fuel-1)
    return do return app "shiftLeftFill" #[←b,←n,←k]
  if op == `Nat.zero then return some (num 0)
  if op == `OfNat.ofNat && xs.size == 3 && nat xs[0]! then
    if let some n := xs[1]!.rawNatLit? then return some (num n)
  if xs.size >= 2 then
    let (f,as) := xs[xs.size-2]!.getAppFnArgs
    if f == `Nat.factorization && as.size == 1 then
      let n ← term as[0]! vs (fuel-1)
      let p ← term xs[xs.size-1]! vs (fuel-1)
      return do return app "factorization" #[←n,←p]
  let pairProjection := if (op == `Prod.fst || op == `Prod.snd) && xs.size == 3 then
    some (if op == `Prod.fst then 0 else 1, xs[2]!) else match e with
    | .proj `Prod i x => some (i,x)
    | _ => none
  if let some (i,x) := pairProjection then
    let (f,as) := x.getAppFnArgs
    if f == `Nat.maxPowDvdDiv && as.size == 2 then
      let p ← term as[0]! vs (fuel-1)
      let n ← term as[1]! vs (fuel-1)
      if i == 0 then return do return app "valuation" #[←p,←n]
      else return do return app "strip" #[←n,←p]
  let projection := if op == `Fin.val && xs.size == 2 then some xs[1]! else match e with | .proj `Fin 0 x => some x | _ => none
  if let some x := projection then
    if let some v := var x vs then return some v
    let w ← withTransparency .all (whnf x)
    let (ctor,fields) := w.getAppFnArgs
    if ctor == `Fin.mk && fields.size == 3 then
      return ← term fields[1]! vs (fuel-1)
  let bin := if op == `Nat.add || (op == `HAdd.hAdd && xs.size == 6 && nat xs[0]!) then "+" else if op == `Nat.mul || (op == `HMul.hMul && xs.size == 6 && nat xs[0]!) then "*" else ""
  if op == `Nat.pred && xs.size == 1 then
    let t ← term xs[0]! vs (fuel-1)
    return do return app "sub" #[←t,num 1]
  let bin := if op == `Nat.sub || (op == `HSub.hSub && xs.size == 6 && nat xs[0]!) then "sub"
    else if op == `Nat.mod || (op == `HMod.hMod && xs.size == 6 && nat xs[0]!) then "mod"
    else if op == `Nat.div || (op == `HDiv.hDiv && xs.size == 6 && nat xs[0]!) then "div"
    else if op == `Nat.pow || (op == `HPow.hPow && xs.size == 6 && nat xs[0]! && nat xs[1]!) then "pow"
    else if op == `padicValNat then "valuation"
    else if op == `Nat.divMaxPow then "strip"
    else if op == `Nat.choose then "choose"
    else if op == `Nat.log then "log"
    else if op == `Nat.clog then "clog"
    else if op == `Nat.ascFactorial then "ascFactorial"
    else if op == `Nat.descFactorial then "descFactorial"
    else if op == `Nat.multichoose then "multichoose"
    else if op == `Nat.gcd then "gcd"
    else if op == `Nat.lcm then "lcm"
    else if op == `Nat.min || (op == `Min.min && xs.size == 4 && nat xs[0]!) then "min"
    else if op == `Nat.max || (op == `Max.max && xs.size == 4 && nat xs[0]!) then "max"
    else bin
  if !bin.isEmpty && xs.size >= 2 then
    let l ← term xs[xs.size-2]! vs (fuel-1)
    let r ← term xs[xs.size-1]! vs (fuel-1)
    return do return app bin #[←l, ←r]
  if xs.size == 1 then
    let tag := if op == `Nat.primeCounting then "primeCounting" else if op == `Nat.primeCounting' then "primeCountingBelow" else if op == `Nat.minFac then "minFac" else if op == `Nat.factorial then "factorial" else if op == `Nat.sqrt then "sqrt" else if op == `Nat.fib then "fib" else if op == `Nat.log2 then "log2" else if op == `Nat.centralBinom then "centralBinom" else ""
    if !tag.isEmpty then
      let v ← term xs[0]! vs (fuel-1)
      return do return app tag #[←v]
  if op == `Nat.succ && xs.size == 1 then
    let t ← term xs[0]! vs (fuel-1)
    return do return app "s" #[←t]
  if let some u ← withTransparency .all (unfoldDefinition? e true) then
    if u != e then
      if let some t ← term u.headBeta vs (fuel-1) then return some t
  let w ← withTransparency .all (whnf e)
  if w == e then return none
  term w vs (fuel-1)
private def atom (e : Expr) (vs : Array Expr) : MetaM (Option (Json × Json)) := do
  let (op,xs) := e.consumeMData.getAppFnArgs
  let tag := if op == `Eq then "=" else if op == `LE.le || op == `Nat.le then "le" else if op == `LT.lt || op == `Nat.lt then "lt" else ""
  if tag.isEmpty || xs.size < 2 then return none
  let l := xs[xs.size-2]!
  let r := xs[xs.size-1]!
  let ty ← inferType l
  if tag == "=" && ty.isAppOfArity `Prod 2 && ty.getAppArgs.all nat then
    let l1 ← term (← mkAppM `Prod.fst #[l]) vs
    let l2 ← term (← mkAppM `Prod.snd #[l]) vs
    let r1 ← term (← mkAppM `Prod.fst #[r]) vs
    let r2 ← term (← mkAppM `Prod.snd #[r]) vs
    return do return (app "and" #[app "=" #[←l1,←r1],app "=" #[←l2,←r2]], .str "pairEq")
  let f := isFin ty
  if !(nat ty || f) then return none
  let l ← if f then mkAppM `Fin.val #[l] else pure l
  let r ← if f then mkAppM `Fin.val #[r] else pure r
  let a ← term l vs
  let b ← term r vs
  if f && tag == "=" then
    let some n ← term ty.getAppArgs[0]! vs | return none
    return do return (app tag #[←a, ←b], app "finEq" #[n])
  return do return (app tag #[←a, ←b], .str "id")
private partial def form (a : Expr) (vs : Array Expr) : MetaM (Option (Json × Json)) := do
  let e := a.consumeMData.headBeta
  let (op,xs) := e.getAppFnArgs
  if op == `Eq && xs.size == 3 && bool xs[0]! then
    let l ← term xs[1]! vs
    let r ← term xs[2]! vs
    return do return (app "beq" #[←l,←r],.str "boolEq")
  if (op == `Dvd.dvd && xs.size == 4 && nat xs[0]!) || (op == `Nat.dvd && xs.size == 2) then
    let l ← term xs[xs.size-2]! vs
    let r ← term xs[xs.size-1]! vs
    return do return (app "dvd" #[←l, ←r],.str "dvd")
  if op == `Nat.Prime && xs.size == 1 then
    let x ← term xs[0]! vs
    return do return (app "prime" #[←x],.str "prime")
  if op == `Nat.Coprime && xs.size == 2 then
    let x ← term xs[0]! vs
    let y ← term xs[1]! vs
    return do return (app "coprime" #[←x,←y],.str "coprime")
  if op == `Nat.ModEq && xs.size == 3 then
    let m ← term xs[0]! vs
    let x ← term xs[1]! vs
    let y ← term xs[2]! vs
    return do return (app "modEq" #[←m,←x,←y],.str "modEq")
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
    let tag := if op == `Iff then "iff" else if op == `Or then "or" else "and"
    return some (app tag #[l,r],app tag #[lc,rc])
  if let .forallE name domain body info := e then
    if nat domain then
      return ← withLocalDecl name info domain fun x => do
        let some (f,c) ← form (body.instantiate1 x) (vs.push x) | return none
        return some (app "all" #[f],app "forallNat" #[c])
    if ← isProp domain then
      let some (p,pc) ← form domain vs | return none
      return ← withLocalDecl name info domain fun x => do
        let some (f,c) ← form (body.instantiate1 x) vs | return none
        return some (app "imp" #[p,f],app "imp" #[pc,c])
  if op == `Membership.mem || op == `Set.Mem then
    let w ← withTransparency .all (whnf e)
    if w != e then return ← form w vs
  if op.toString.endsWith "minFacProp" || op == `AntitoneOn || op == `Monotone || op == `Set.Mem || op == `Set.Ioi || op == `Function.Surjective then
    if let some w ← withTransparency .all (unfoldDefinition? e true) then
      if w != e then return ← form w.headBeta vs
  if op == `Exists && xs.size == 2 && nat xs[0]! then
    return ← withLocalDeclD `witness (mkConst `Nat) fun x => do
      let some (f,c) ← form (mkApp xs[1]! x).headBeta (vs.push x) | return none
      return some (app "ex" #[f],app "existsNat" #[c])
  if let some (f,c) ← atom e vs then return some (f,c)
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
  withTransparency .all <| forallTelescopeReducing ci.type fun xs target => do
    let mut vs := #[]
    let mut conditions : Array (Expr × String) := #[]
    let mut args : Array String := #[]
    let mut binders : Array String := #[]
    let mut signature : Array Json := #[]
    for x in xs do
      let ty ← inferType x
      let b := "x" ++ toString binders.size
      binders := binders.push b
      let bi := ((← getLCtx).get! x.fvarId!).binderInfo
      let mode := match bi with | .default => "explicit" | .implicit => "implicit" | .strictImplicit => "implicit" | .instImplicit => "instance"
      if nat ty then
        signature := signature.push (app "nat" #[.str b,.str mode])
        vs := vs.push x
        args := args.push b
      else if bool ty then
        signature := signature.push (app "bool" #[.str b,.str mode])
        vs := vs.push x
        args := args.push (b++".toNat")
        let p ← mkAppM `Bool.toNat #[x]
        let p ← mkAppM `LE.le #[p,mkNatLit 1]
        conditions := conditions.push (p,"(Peanlib.BitView.codeBound "++b++")")
      else if isFin ty then
        let some bound ← term ty.getAppArgs[0]! vs | return none
        signature := signature.push (app "fin" #[.str b,.str mode,bound])
        vs := vs.push x
        args := args.push (b++".val")
        let p ← mkAppM `Fin.val #[x]
        let p ← mkAppM `LT.lt #[p,ty.getAppArgs[0]!]
        conditions := conditions.push (p,b++".isLt")
      else if ty.getAppFn.isConstOf `NeZero && ty.getAppArgs.size == 2 && nat ty.getAppArgs[0]! then
        let some value ← term ty.getAppArgs[1]! vs | return none
        signature := signature.push (app "nezero" #[.str b,.str mode,value])
        let p ← mkAppM `LT.lt #[mkNatLit 0,ty.getAppArgs[1]!]
        conditions := conditions.push (p,"(Nat.pos_of_ne_zero "++b++".ne)")
      else if ty.getAppFn.isConstOf `Fact && ty.getAppArgs.size == 1 then
        let some (q,c) ← form ty.getAppArgs[0]! vs | return none
        signature := signature.push (app "fact" #[.str b,.str mode,q,c])
        conditions := conditions.push (ty.getAppArgs[0]!,b++".out")
      else if ← isProp ty then
        let some (q,c) ← form ty vs | return none
        signature := signature.push (app "prop" #[.str b,.str mode,q,c])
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
    return some (toJson (name.toString,typ.pretty,binders,args,goal,conversion,bridges,(signature,g,conversion)))
set_option maxHeartbeats 0 in
set_option pp.fullNames true in
set_option pp.universes false in
run_cmd liftTermElabM do
  let env ← getEnv
  let out ← IO.FS.Handle.mk ".work/nat-bit14/candidates.ndjson" .write
  let mut n := 0
  for line in ← IO.FS.lines ".work/nat-bit14/names.txt" do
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



















