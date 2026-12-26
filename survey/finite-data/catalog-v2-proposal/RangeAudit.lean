import Lean
open Lean

structure Want where
  module : String
  category : String
  line : Nat
  col : Nat
  isPrivate : Bool

def parseWant (j : Json) : Except String (String × Want) := do
  let arr ← j.getArr?
  unless arr.size == 6 do throw "bad row"
  let n ← arr[0]!.getStr?
  let m ← arr[1]!.getStr?
  let cat ← arr[2]!.getStr?
  let l ← arr[3]!.getNat?
  let c ← arr[4]!.getNat?
  let priv ← arr[5]!.getBool?
  pure (n,⟨m,cat,l,c,priv⟩)

def runAudit (wants : Std.HashMap String Want) : CoreM (Array Json) := do
  let env ← getEnv
  let mut seen : Std.HashSet String := {}
  let mut rows := #[]
  for mod in env.header.modules, data in env.header.moduleData do
    for d in data.constants do
      let label:=d.name.toString
      if let some w := wants[label]? then
        if seen.contains label then throwError "duplicate name: {label}"
        seen := seen.insert label
        unless mod.module.toString=w.module do throwError "owning module mismatch: {label}"
        match d with
        | .thmInfo _=>pure ()
        | _=>throwError "not theorem: {label}"
        let actual ← Lean.findDeclarationRanges? d.name
        let serverRange := Lean.declRangeExt.find? (level := .server) env d.name
        let metadata:=fun r : DeclarationRanges =>
          Json.arr #[toJson r.selectionRange.pos.line,toJson r.selectionRange.charUtf16,toJson r.selectionRange.endPos.line,toJson r.selectionRange.endCharUtf16,toJson r.range.pos.line,toJson r.range.endPos.line]
        let actualJ:=actual.map metadata |>.getD Json.null
        let serverJ:=serverRange.map metadata |>.getD Json.null
        rows := rows.push (Json.arr #[toJson label,toJson w.module,toJson w.category,toJson w.line,toJson w.col,toJson w.isPrivate,actualJ,serverJ])
  for (label,w) in wants.toArray do
    if !seen.contains label then
      rows:=rows.push (Json.arr #[toJson label,toJson w.module,toJson w.category,toJson w.line,toJson w.col,toJson w.isPrivate,Json.null,Json.null])
  pure rows

unsafe def main (args : List String) : IO Unit := do
  let [input,output] := args | throw (IO.userError "usage: RangeAudit.lean INPUT OUTPUT")
  let js ← IO.FS.readFile input
  let .ok parsed := Json.parse js | throw (IO.userError "invalid input JSON")
  let .ok arr := parsed.getArr? | throw (IO.userError "bad input")
  let mut wants : Std.HashMap String Want := {}
  for j in arr do
    let .ok (name,w) := parseWant j | throw (IO.userError "bad admission row")
    if wants.contains name then throw (IO.userError "duplicate admission")
    wants := wants.insert name w
  Lean.initSearchPath (← Lean.findSysroot)
  Lean.enableInitializersExecution
  let env ← Lean.importModules #[{module := `Mathlib}] {} (loadExts := true) (level := .private)
  let rows ← (runAudit wants).toIO' {fileName := input,fileMap := default} {env := env}
  IO.FS.writeFile output ((Json.arr rows).compress++"
")
  IO.println s!"Audited {rows.size} admission names with independent Lean declaration-range and server extension lookup."
