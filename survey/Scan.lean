/-
  Optional, untrusted inventory tooling. This reads elaborated declaration
  types from the whole pinned Mathlib, never theorem bodies. Neither the
  scanner nor Mathlib is available to the PA checker or standalone replays.
-/
import Mathlib

open Lean
namespace Peanlib.Survey

private def app (op : String) (args : Array Json) : Json :=
  .arr (#[.str op] ++ args)

private def nat (e : Expr) : Bool := e.isConstOf `Nat

private def inst (e : Expr) (n : Name) : Bool :=
  e.isConstOf n

private def binaryInst (e : Expr) (op instName : Name) : Bool :=
  let (f, args) := e.getAppFnArgs
  f == op && args.size == 2 && nat args[0]! && inst args[1]! instName

private def natPowerInst (e : Expr) : Bool :=
  let (f,xs) := e.getAppFnArgs
  f == `instHPow && xs.size == 3 && nat xs[0]! && nat xs[1]! &&
    binaryInst xs[2]! `instPowNat `instNatPowNat

private def clean (e : Expr) : Expr := e.consumeMData

-- Refuse nonstandard algebraic instances, even on Nat. The digit string
-- format avoids rounding a large numeral in JavaScript.
private partial def term (a : Expr) : Option Json := do
  let e := clean a
  match e with
  | .bvar i => return app "v" #[toJson i]
  | .letE _ t v b _ => guard (nat t); term (b.instantiate1 v)
  | .lit (.natVal n) => return app "num" #[.str (toString n)]
  | _ =>
    let (op,xs) := e.getAppFnArgs
    if op == `Nat.zero && xs.isEmpty then return app "num" #[.str "0"]
    if op == `OfNat.ofNat && xs.size == 3 && nat xs[0]! then
      let n ← xs[1]!.rawNatLit?
      let (i,ys) := xs[2]!.getAppFnArgs
      guard (i == `instOfNatNat && ys.size == 1 && ys[0]!.rawNatLit? == some n)
      return app "num" #[.str (toString n)]
    if xs.size == 1 then
      let tag ← match op with
        | `Nat.succ => some "s" | `Nat.pred => some "pred"
        | `Nat.factorial => some "factorial" | `Nat.sqrt => some "sqrt"
        | `Nat.log2 => some "log2" | `Nat.totient => some "totient"
        | `Nat.fib => some "fib" | _ => none
      return app tag #[← term xs[0]!]
    if xs.size == 2 then
      let tag ← match op with
        | `Nat.add => some "+" | `Nat.mul => some "*" | `Nat.sub => some "sub"
        | `Nat.div => some "div" | `Nat.mod => some "mod" | `Nat.pow => some "pow"
        | `Nat.min => some "min" | `Nat.max => some "max" | `Nat.dist => some "dist"
        | `Nat.gcd => some "gcd" | `Nat.lcm => some "lcm" | `Nat.choose => some "choose"
        | `Nat.log => some "log" | `Nat.clog => some "clog"
        | _ => none
      return app tag #[← term xs[0]!, ← term xs[1]!]
    if xs.size == 4 && nat xs[0]! then
      let tag ← match op with
        | `Max.max => do guard (inst xs[1]! `Nat.instMax); pure "max"
        | `Min.min => do guard (inst xs[1]! `instMinNat); pure "min"
        | _ => none
      return app tag #[← term xs[2]!, ← term xs[3]!]
    if xs.size == 6 && nat xs[0]! && nat xs[1]! && nat xs[2]! then
      let (tag,i,j) ← match op with
        | `HAdd.hAdd => some ("+",`instHAdd,`instAddNat)
        | `HMul.hMul => some ("*",`instHMul,`instMulNat)
        | `HSub.hSub => some ("sub",`instHSub,`instSubNat)
        | `HDiv.hDiv => some ("div",`instHDiv,`Nat.instDiv)
        | `HMod.hMod => some ("mod",`instHMod,`Nat.instMod)
        | `HPow.hPow => some ("pow",`instHPow,`instNatPowNat)
        | _ => none
      guard (if tag == "pow" then natPowerInst xs[3]! else binaryInst xs[3]! i j)
      return app tag #[← term xs[4]!, ← term xs[5]!]
    none

private partial def formula (a : Expr) : Option Json := do
  let e := clean a
  match e with
  | .forallE _ t b _ =>
    if nat t then return app "all" #[← formula b]
    guard (!b.hasLooseBVar 0)
    return app "imp" #[← formula t, ← formula (b.lowerLooseBVars 1 1)]
  | .letE _ _ v b _ => formula (b.instantiate1 v)
  | _ =>
    let (op,xs) := e.getAppFnArgs
    if op == `False && xs.isEmpty then return app "bot" #[]
    if op == `True && xs.isEmpty then return app "true" #[]
    if op == `Not && xs.size == 1 then return app "not" #[← formula xs[0]!]
    if op == `Exists && xs.size == 2 && nat xs[0]! then
      let .lam _ t b _ := clean xs[1]! | none
      guard (nat t)
      return app "ex" #[← formula b]
    if xs.size == 2 && (op == `And || op == `Or || op == `Iff) then
      let tag := if op == `And then "and" else if op == `Or then "or" else "iff"
      return app tag #[← formula xs[0]!, ← formula xs[1]!]
    if op == `Nat.Prime && xs.size == 1 then return app "prime" #[← term xs[0]!]
    if op == `Nat.ModEq && xs.size == 3 then
      return app "modEq" #[← term xs[0]!, ← term xs[1]!, ← term xs[2]!]
    if op == `Odd && xs.size == 3 && nat xs[0]! && inst xs[1]! `Nat.instSemiring then
      return app "odd" #[← term xs[2]!]
    if op == `Even && xs.size == 3 && nat xs[0]! && inst xs[1]! `instAddNat then
      return app "even" #[← term xs[2]!]
    if xs.size == 2 then
      let tag ← match op with
        | `Nat.le => some "le" | `Nat.lt => some "lt"
        | `Nat.Coprime => some "coprime" | `Nat.dvd => some "dvd"
        | _ => none
      return app tag #[← term xs[0]!, ← term xs[1]!]
    if xs.size == 3 && nat xs[0]! && (op == `Eq || op == `Ne) then
      let f := app "=" #[← term xs[1]!, ← term xs[2]!]
      return if op == `Eq then f else app "not" #[f]
    if xs.size == 4 && nat xs[0]! then
      let (tag,i,swap) ← match op with
        | `LE.le => some ("le", `instLENat, false)
        | `LT.lt => some ("lt", `instLTNat, false)
        | `GE.ge => some ("le", `instLENat, true)
        | `GT.gt => some ("lt", `instLTNat, true)
        | `Dvd.dvd => some ("dvd", `Nat.instDvd, false)
        | _ => none
      guard (inst xs[1]! i)
      let l ← term xs[2]!
      let r ← term xs[3]!
      return if swap then app tag #[r,l] else app tag #[l,r]
    none

-- Emit per-module arrays so a second pass can join against .ilean source
-- locations. Only compiler-recognized theorems qualify as proof obligations.
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let out ← IO.FS.Handle.mk ".work/declarations.ndjson" .write
  let mut count := 0
  for mod in env.header.modules, data in env.header.moduleData do
    unless Name.isPrefixOf `Mathlib mod.module do continue
    let mut rows : Array Json := #[]
    for d in data.constants do
      let name := d.name.toString
      let row := match d with
        | .thmInfo t =>
          match formula t.type with
          | some tree => Json.arr #[.str name, .str "t", tree]
          | none => Json.arr #[.str name, .str "t"]
        | _ => Json.arr #[.str name, .str "d"]
      rows := rows.push row
    out.putStrLn (Json.arr #[.str mod.module.toString, .arr rows]).compress
    count := count + 1
  out.flush
  IO.println s!"Read {count} Mathlib modules."

end Peanlib.Survey
