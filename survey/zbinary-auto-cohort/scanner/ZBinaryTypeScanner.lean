import Lean
/-! Untrusted elaborated-type scanner. Recognition supplies syntax, never
    proof credit; theorem bodies are not inspected. -/
namespace ZBinaryTypeScanner
open Lean Elab Command

private def jarr (xs : Array Json) : Json := .arr xs
private def str (s : String) : Json := .str s
private def app (s : String) (xs : Array Json) : Json := jarr (#[str s] ++ xs)
def kind (e : Expr) : Option String :=
  if e.isConstOf `Nat then some "Nat"
  else if e.isConstOf `Int then some "Int"
  else if e.isConstOf `PosNum then some "PosNum"
  else if e.isConstOf `Num then some "Num"
  else if e.isConstOf `ZNum then some "ZNum"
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
    if ty == "PosNum" then
      if op == `PosNum.one && xs.isEmpty then return app "const" #[str ty,toJson (1:Nat)]
      if xs.size == 1 then
        let tag ← match op with
          | `PosNum.succ => some "succ"
          | `PosNum.bit0 => some "bit0"
          | `PosNum.bit1 => some "bit1"
          | `Num.succ' => some "numSucc"
          | _ => none
        return mkOp ty tag #[← term xs[0]! (if tag == "numSucc" then "Num" else ty) ctx]
    if ty == "Num" then
      if op == `Num.zero && xs.isEmpty then return app "const" #[str ty,toJson (0:Nat)]
      if op == `Num.pos && xs.size == 1 then return mkOp ty "pos" #[← term xs[0]! "PosNum" ctx]
      if op == `castPosNum && xs.size == 4 && kind xs[0]! == some "Num" then
        return mkOp ty "pCastNum" #[← term xs[3]! "PosNum" ctx]
      if xs.size == 1 then
        let tag ← match op with
          | `Num.succ => some "succ"
          | `Num.bit0 => some "bit0"
          | `Num.bit1 => some "bit1"
          | _ => none
        return mkOp ty tag #[← term xs[0]! ty ctx]
    if ty == "ZNum" then
      if op == `ZNum.zero && xs.isEmpty then return app "const" #[str ty,toJson (0:Nat)]
      if (op == `Neg.neg && xs.size == 3 && kind xs[0]! == some ty) || (op == `ZNum.zNeg && xs.size == 1) then
        return mkOp ty "neg" #[← term xs[xs.size-1]! ty ctx]
      if op == `ZNum.pos && xs.size == 1 then
        return mkOp ty "zpos" #[← term xs[0]! "PosNum" ctx]
      if op == `ZNum.neg && xs.size == 1 then
        return mkOp ty "zneg" #[← term xs[0]! "PosNum" ctx]
      if op == `Num.toZNum && xs.size == 1 then
        return mkOp ty "toZNum" #[← term xs[0]! "Num" ctx]
      if op == `Num.toZNumNeg && xs.size == 1 then
        return mkOp ty "toZNumNeg" #[← term xs[0]! "Num" ctx]
      if xs.size == 1 then
        let tag ← match op with
          | `ZNum.succ => some "succ"
          | `ZNum.pred => some "pred"
          | `ZNum.bit0 => some "bit0"
          | `ZNum.bit1 => some "bit1"
          | `ZNum.bitm1 => some "bitm1"
          | _ => none
        return mkOp ty tag #[← term xs[0]! ty ctx]
    if ty == "Nat" then
      if op == `castPosNum && xs.size == 4 && kind xs[0]! == some "Nat" then
        return mkOp ty "pCast" #[← term xs[3]! "PosNum" ctx]
      if op == `castNum && xs.size == 5 && kind xs[0]! == some "Nat" then
        return mkOp ty "nCast" #[← term xs[4]! "Num" ctx]
    if ty == "Int" then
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
    if xs.size == 2 then
      let tag ← match op,ty with
        | `Nat.add,"Nat" | `Int.add,"Int" | `PosNum.add,"PosNum" | `Num.add,"Num" => some "add"
        | `Nat.mul,"Nat" | `Int.mul,"Int" | `PosNum.mul,"PosNum" | `Num.mul,"Num" => some "mul"
        | `Int.sub,"Int" => some "sub"
        | _,_ => none
      return mkOp ty tag #[← term xs[0]! ty ctx,← term xs[1]! ty ctx]
    if xs.size == 6 && kind xs[0]! == some ty && kind xs[1]! == some ty && kind xs[2]! == some ty then
      let tag ← match op with
        | `HAdd.hAdd => some "add"
        | `HMul.hMul => some "mul"
        | `HSub.hSub => if ty == "Int" then some "sub" else none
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
        if (repr.splitOn "\"ZNum\"").length > 1 then
          signed := signed+1
          out.putStrLn (jarr #[str name,ast]).compress
      | none => pure ()
    | _ => absent := absent+1
  out.flush
  logInfo m!"signed scanner: {found} theorem types read, {absent} unresolved/unimported, {signed} recognized in conservative Nat/Int grammar"
end ZBinaryTypeScanner

