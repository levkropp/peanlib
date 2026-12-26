import SiegelSemantic
import Lean.Util.CollectAxioms
open Lean Elab Command
set_option maxHeartbeats 0
set_option maxRecDepth 100000
partial def sourceClosure (env : Environment) (todo : List Name) (seen : NameSet := {}) : NameSet :=
  match todo with
  | [] => seen
  | n::rest =>
    if seen.contains n then sourceClosure env rest seen
    else
      let next := match env.find? n with
        | none=>[]
        | some c=>c.type.getUsedConstants.toList ++ ((c.value? true).map (fun v=>v.getUsedConstants.toList)).getD []
      sourceClosure env (next++rest) (seen.insert n)
def sourceOccurs (src : Name) (closure : NameSet) : Bool := closure.contains src
run_cmd liftTermElabM do
  let env ← getEnv
  let target := `Peanlib.SiegelSemantic.codedWhole
  let targetReach := sourceClosure env [target]
  let codeType := mkConst `Peanlib.SiegelSemantic.CodedTarget
  let forbidden := #[`Int.Matrix.exists_ne_zero_int_vec_norm_le,`Int.Matrix.exists_ne_zero_int_vec_norm_le']
  for (src,rawName,eqName,rawTo,codedTo) in #[
    (`Int.Matrix.exists_ne_zero_int_vec_norm_le,`Peanlib.SiegelNative.RawSource,`Peanlib.SiegelSemantic.fullEquivalence,`Peanlib.SiegelSemantic.rawToCoded,`Peanlib.SiegelSemantic.codedToRaw),
    (`Int.Matrix.exists_ne_zero_int_vec_norm_le',`Peanlib.SiegelAlias.RawPrimeSource,`Peanlib.SiegelSemantic.primeEquivalence,`Peanlib.SiegelSemantic.rawPrimeToCoded,`Peanlib.SiegelSemantic.codedToRawPrime)] do
    let some (.thmInfo raw) := env.find? src | throwError "actual raw source unavailable"
    let some (.thmInfo eq) := env.find? eqName | throwError "equivalence unavailable"
    let lvls := raw.levelParams.map Level.param
    let .ok true := Kernel.isDefEq env {} raw.type (mkConst rawName lvls) | throwError "raw type mismatch"
    let equivType := mkApp2 (mkConst ``Iff) raw.type codeType
    let .ok true := Kernel.isDefEq env {} equivType (eq.type.instantiateLevelParams eq.levelParams lvls) | throwError "raw equivalence type mismatch"
    let .ok _ := Kernel.check env {} (Expr.letE `checked equivType (mkConst eqName lvls) (.bvar 0) false) | throwError "raw equivalence typed assignment rejected"
    let rawToType ← mkArrow raw.type codeType
    let codedToType ← mkArrow codeType raw.type
    for (nm,ty) in [(rawTo,rawToType),(codedTo,codedToType)] do
      let some (.thmInfo c) := env.find? nm | throwError "direction unavailable"
      let .ok true := Kernel.isDefEq env {} ty (c.type.instantiateLevelParams c.levelParams lvls) | throwError "raw one-direction type mismatch"
      let .ok _ := Kernel.check env {} (Expr.letE `direction ty (mkConst nm lvls) (.bvar 0) false) | throwError "raw one-direction typed assignment rejected"
    for f in forbidden do
      if sourceOccurs f targetReach then throwError "original source proof occurs transitively in coded proof"
    for cert in #[`SiegelFormal.exportedNegative,`SiegelFormal.fullDerivation,`SiegelTerminal.verified] do
      unless sourceOccurs cert targetReach do throwError "actual composed PA derivation not reached"
    for decl in #[eqName,rawTo,codedTo] do
      let reach := sourceClosure env [decl]
      for f in forbidden do
        if sourceOccurs f reach then throwError "original source proof occurs transitively"
      for closed in #[target,`SiegelFormal.exportedNegative,`SiegelFormal.fullDerivation,`SiegelTerminal.verified] do
        if sourceOccurs closed reach then throwError "equivalence improperly assumes the closed coded theorem"
    let mut rawDeps : Array String := #[]
    for c in raw.type.getUsedConstants do
      for ax in ← collectAxioms c do
        unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
    let eqDeps := (← collectAxioms eqName).map Name.toString
    let codedDeps := (← collectAxioms target).map Name.toString
    unless codedDeps.isEmpty do throwError "coded target has axiom dependencies"
    for ax in rawDeps ++ eqDeps do
      unless #["propext","Classical.choice","Quot.sound"].contains ax do throwError "unexpected host axiom"
    IO.println (toJson (rawDeps,(eqDeps,codedDeps))).compress
    IO.println "fresh raw-to-coded typed assignment accepted; source theorem absent transitively"
  IO.println "opaque-inclusive type/value traversal confirms actual SiegelFormal.exportedNegative and fullDerivation reached; both original full source proof constants absent"
#print axioms Peanlib.SiegelSemantic.fullEquivalence
#print axioms Peanlib.SiegelSemantic.primeEquivalence
#print axioms Peanlib.SiegelSemantic.codedWhole
#print axioms Peanlib.SiegelSemantic.rawToCoded
#print axioms Peanlib.SiegelSemantic.codedToRaw
#print axioms Peanlib.SiegelSemantic.rawPrimeToCoded
#print axioms Peanlib.SiegelSemantic.codedToRawPrime
