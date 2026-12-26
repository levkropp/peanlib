import Native
import Mathlib.Data.Rat.Denumerable
import Mathlib.SetTheory.Cardinal.Rat
import Lean.Util.CollectAxioms
open Lean Elab Command
set_option maxRecDepth 16384
set_option maxHeartbeats 128000000
partial def uses (env:Environment) (goal:Name) (todo:List Name) (seen:NameSet:={}):Bool :=
 match todo with
 | []=>false
 | n::rest=>if n=goal then true else if seen.contains n then uses env goal rest seen else
   let next:=match env.find? n with
   | none=>[]
   | some c=>c.type.getUsedConstants.toList ++ ((c.value? (allowOpaque := true)).map (fun v=>v.getUsedConstants.toList)).getD []
   uses env goal (next++rest) (seen.insert n)
run_cmd liftTermElabM do
 let env←getEnv
 let src:=`Cardinal.mkRat
 let pfName:=`Peanlib.CalkinWilf.rational_countable
 let enumName:=`Peanlib.CalkinWilf.rationalEnumeration
 let some (.thmInfo raw):=env.find? src | throwError "missing actual pinned original source"
 let some (.thmInfo pf):=env.find? pfName | throwError "missing native source proof"
 let .ok true:=Kernel.isDefEq env {} raw.type pf.type | throwError "full actual original source proposition type mismatch"
 let .ok _:=Kernel.check env {} (Expr.letE `_checked raw.type (mkConst pfName) (.bvar 0) false) | throwError "full actual typed source assignment failed"
 let forbidden := [src,`Rat.instEncodable,`Rat.instDenumerable,`Encodable.encode,`Encodable.decode,`Denumerable.ofEncodableOfInfinite,`Cardinal.mk_eq_aleph0]
 for name in forbidden do
   unless (env.find? name).isSome do throwError "expected forbidden stock enumeration declaration missing: {name}"
   if uses env name [pfName,enumName] then throwError "forbidden original/stock enumeration source used transitively: {name}"
 let roots := [`Replay.exportedNegative,`Replay.verified,`CWSignedReplay.exportedNegative,`CWSignedReplay.verified]
 for name in roots do
   unless uses env name [pfName,enumName] do throwError "actual PA proof root not reached: {name}"
   let ax←collectAxioms name
   unless ax.isEmpty do throwError "PA proof root has axioms"
 let mut rawDeps:Array String:=#[]
 for c in raw.type.getUsedConstants do
   for ax in ←collectAxioms c do
     unless rawDeps.contains ax.toString do rawDeps:=rawDeps.push ax.toString
 let pfDeps:=(←collectAxioms pfName).map Name.toString
 let enumDeps:=(←collectAxioms enumName).map Name.toString
 for ax in pfDeps++enumDeps do
   unless #["propext","Classical.choice","Quot.sound"].contains ax do throwError "unapproved host axiom {ax}"
 IO.println (toJson (rawDeps,pfDeps,enumDeps)).compress
 IO.println "Fresh actual Cardinal.mkRat full original typed assignment accepted; original theorem and stock rational enumeration excluded transitively (including opaque values); both independently verified PA components reached."
#print axioms Peanlib.CalkinWilf.rational_countable
#print axioms Peanlib.CalkinWilf.rationalEnumeration
#print axioms Peanlib.CalkinWilf.certified
#print axioms Peanlib.CalkinWilfSigned.certified