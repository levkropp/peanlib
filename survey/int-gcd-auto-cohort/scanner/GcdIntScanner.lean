import Lean
/-! Untrusted elaborated-type scanner. Recognition supplies syntax, never
    proof credit; theorem bodies are not inspected. -/
namespace GcdIntScanner
open Lean Elab Command

private def jarr (xs : Array Json) : Json := .arr xs
private def str (s : String) : Json := .str s
private def app (s : String) (xs : Array Json) : Json := jarr (#[str s] ++ xs)
def kind (e : Expr) : Option String :=
  if e.isConstOf `Nat then some "Nat"
  else if e.isConstOf `Int then some "Int"
  else none
private def mkOp (ty op : String) (args : Array Json) : Json :=
  jarr (#[str "op",str ty,str op] ++ args)
partial def term (a : Expr) (ty : String) (ctx : List String) : Option Json := do
  let e := a.consumeMData
  match e with
  | .bvar i =>
    guard (ctx[i]? == some ty)
    return app "var" #[str ty,toJson i]
  | .letE _ t v body _ =>
    guard ((kind t).isSome)
    term (body.instantiate1 v) ty ctx
  | .lit (.natVal n) =>
    guard (ty == "Nat")
    guard (n ≤ 255)
    return app "const" #[str ty,toJson n]
  | _ =>
    let (op,xs) := e.getAppFnArgs
    if op == `Nat.zero && xs.isEmpty && ty == "Nat" then return app "const" #[str ty,toJson (0:Nat)]
    if op == `OfNat.ofNat && xs.size == 3 && kind xs[0]! == some ty then
      let n ← xs[1]!.rawNatLit?
      guard (n ≤ 255)
      return app "const" #[str ty,toJson n]
    if ty == "Nat" then
      if (op == `Int.gcd || op == `Int.lcm) && xs.size == 2 then
        return mkOp ty (if op == `Int.gcd then "gcdInt" else "lcmInt") #[← term xs[0]! "Int" ctx,← term xs[1]! "Int" ctx]
      if (op == `Nat.gcd || op == `Nat.lcm || op == `Nat.div || op == `Nat.mod) && xs.size == 2 then
        let opName := if op == `Nat.gcd then "gcdNat" else if op == `Nat.lcm then "lcmNat" else if op == `Nat.div then "div" else "mod"
        return mkOp ty opName #[← term xs[0]! "Nat" ctx,← term xs[1]! "Nat" ctx]
      if op == `Int.natAbs && xs.size == 1 then
        return mkOp ty "natAbs" #[← term xs[0]! "Int" ctx]
      if op == `Int.toNat && xs.size == 1 then
        return mkOp ty "toNat" #[← term xs[0]! "Int" ctx]
    if ty == "Int" then
      if op == `Int.sign && xs.size == 1 then
        return mkOp ty "sign" #[← term xs[0]! "Int" ctx]
      if op == `abs && xs.size == 4 && kind xs[0]! == some "Int" then
        return mkOp ty "abs" #[← term xs[3]! "Int" ctx]
      if op == `Int.ofNat && xs.size == 1 then
        return mkOp ty "natCast" #[← term xs[0]! "Nat" ctx]
      if (op == `NatCast.natCast || op == `Nat.cast) && xs.size == 3 && kind xs[0]! == some "Int" then
        return mkOp ty "natCast" #[← term xs[2]! "Nat" ctx]
      if op == `Int.negSucc && xs.size == 1 then
        return mkOp ty "neg" #[mkOp ty "natCast" #[mkOp "Nat" "succ" #[← term xs[0]! "Nat" ctx]]]
      if op == `Int.negOfNat && xs.size == 1 then
        return mkOp ty "neg" #[mkOp ty "natCast" #[← term xs[0]! "Nat" ctx]]
      if op == `Int.subNatNat && xs.size == 2 then
        return mkOp ty "sub" #[mkOp ty "natCast" #[← term xs[0]! "Nat" ctx], mkOp ty "natCast" #[← term xs[1]! "Nat" ctx]]
      if (op == `Int.neg && xs.size == 1) || (op == `Neg.neg && xs.size == 3 && kind xs[0]! == some ty) then
        return mkOp ty "neg" #[← term xs[xs.size-1]! ty ctx]
      if (op == `Int.succ || op == `Int.pred) && xs.size == 1 then
        let nm := if op == `Int.succ then "add" else "sub"
        return mkOp ty nm #[← term xs[0]! ty ctx,app "const" #[str ty,toJson (1:Nat)]]
      if op == `HSMul.hSMul && xs.size == 6 && kind xs[1]! == some "Int" && kind xs[2]! == some "Int" then
        let t ← kind xs[0]!
        let x ← term xs[4]! t ctx
        return mkOp ty "mul" #[if t == "Nat" then mkOp ty "natCast" #[x] else x, ← term xs[5]! "Int" ctx]
    if ty == "Nat" && op == `Nat.succ && xs.size == 1 then
      return mkOp ty "succ" #[← term xs[0]! ty ctx]
    if (op == `HPow.hPow || op == `Pow.pow) && xs.size >= 4 then
      let n ← xs[xs.size-1]!.rawNatLit?
      guard (n ≤ 4)
      return mkOp ty "powFixed" #[← term xs[xs.size-2]! ty ctx,toJson n]
    if xs.size == 2 then
      let tag ← match op,ty with
        | `Nat.add,"Nat" | `Int.add,"Int" => some "add"
        | `Nat.mul,"Nat" | `Int.mul,"Int" => some "mul"
        | `Int.sub,"Int" => some "sub"
        | `Nat.sub,"Nat" => some "tsub"
        | `Int.ediv,"Int" => some "div"
        | `Int.emod,"Int" => some "mod"
        | _,_ => none
      return mkOp ty tag #[← term xs[0]! ty ctx,← term xs[1]! ty ctx]
    if xs.size == 6 && kind xs[0]! == some ty && kind xs[1]! == some ty && kind xs[2]! == some ty then
      let tag ← match op with
        | `HAdd.hAdd => some "add"
        | `HMul.hMul => some "mul"
        | `HSub.hSub => if ty == "Int" then some "sub" else if ty == "Nat" then some "tsub" else none
        | `HDiv.hDiv => if ty == "Int" then some "div" else none
        | `HMod.hMod => if ty == "Int" then some "mod" else none
        | _ => none
      return mkOp ty tag #[← term xs[4]! ty ctx,← term xs[5]! ty ctx]
    none
partial def formula (a : Expr) (ctx : List String) : Option Json := do
  let e := a.consumeMData
  match e with
  | .forallE _ t b _ =>
    guard (!b.hasLooseBVar 0)
    return app "imp" #[← formula t ctx,← formula (b.lowerLooseBVars 1 1) ctx]
  | .letE _ _ v b _ => formula (b.instantiate1 v) ctx
  | _ =>
    let (op,xs) := e.getAppFnArgs
    if op == `Dvd.dvd && xs.size == 4 then
      let ty ← kind xs[0]!
      return app "dvd" #[← term xs[2]! ty ctx,← term xs[3]! ty ctx]
    if op == `Nat.Coprime && xs.size == 2 then
      return app "coprime" #[← term xs[0]! "Nat" ctx,← term xs[1]! "Nat" ctx]
    if op == `Int.ModEq && xs.size == 3 then
      return app "modeq" #[← term xs[0]! "Int" ctx,← term xs[1]! "Int" ctx,← term xs[2]! "Int" ctx]
    if op == `False && xs.isEmpty then return app "false" #[]
    if op == `True && xs.isEmpty then return app "true" #[]
    if op == `Not && xs.size == 1 then return app "not" #[← formula xs[0]! ctx]
    if xs.size == 2 && (op == `And || op == `Or || op == `Iff) then
      let tag := if op == `And then "and" else if op == `Or then "or" else "iff"
      return app tag #[← formula xs[0]! ctx,← formula xs[1]! ctx]
    if xs.size == 3 && (op == `Eq || op == `Ne) then
      let ty ← kind xs[0]!
      let f := app "eq" #[str ty,← term xs[1]! ty ctx,← term xs[2]! ty ctx]
      return if op == `Eq then f else app "not" #[f]
    if xs.size == 2 then
      let (tag,ty) ← match op with
        | `Nat.le => some ("le","Nat")
        | `Nat.lt => some ("lt","Nat")
        | `Int.le => some ("le","Int")
        | `Int.lt => some ("lt","Int")
        | _ => none
      return app tag #[str ty,← term xs[0]! ty ctx,← term xs[1]! ty ctx]
    if xs.size == 4 then
      let ty ← kind xs[0]!
      let (tag,swapped) ← match op with
        | `LE.le => some ("le",false)
        | `LT.lt => some ("lt",false)
        | `GE.ge => some ("le",true)
        | `GT.gt => some ("lt",true)
        | _ => none
      let x ← term xs[2]! ty ctx
      let y ← term xs[3]! ty ctx
      return if swapped then app tag #[str ty,y,x] else app tag #[str ty,x,y]
    none
partial def parse (e : Expr) (ctx : List String := []) : Option Json := do
  match e.consumeMData with
  | .forallE _ ty b _ =>
    match kind ty with
    | some t => parse b (t::ctx)
    | none => return app "type" #[toJson ctx.reverse,← formula e ctx]
  | _ => return app "type" #[toJson ctx.reverse,← formula e ctx]
def scan (input output : System.FilePath) : CommandElabM Unit := do
  let env ← getEnv
  let data ← IO.FS.readFile input
  let names := (data.splitOn "\n").filter (fun s => !s.isEmpty)
  let out ← IO.FS.Handle.mk output .write
  let mut found : Nat := 0
  let mut absent : Nat := 0
  let mut signed : Nat := 0
  for name in names do
    match env.find? name.toName with
    | some (.thmInfo t) =>
      found := found+1
      match parse t.type with
      | some ast =>
        let repr := ast.compress
        if (repr.splitOn "\"gcdInt\"").length > 1 || (repr.splitOn "\"lcmInt\"").length > 1 then
          signed := signed+1
          out.putStrLn (jarr #[str name,ast]).compress
      | none => pure ()
    | _ => absent := absent+1
  out.flush
  logInfo m!"signed scanner: {found} theorem types read, {absent} unresolved/unimported, {signed} recognized in signed magnitude/sign/truncated-cast/power grammar"
end GcdIntScanner

