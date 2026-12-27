import fs from 'node:fs';import assert from 'node:assert/strict';
const candidates=JSON.parse(fs.readFileSync('candidates.json','utf8'));const groups=candidates.groups;
const [module,mode,observed,only]=process.argv.slice(2);assert.ok(groups[module]);assert.ok(['probe','raw','normalized','carrier'].includes(mode));
if(mode==='carrier'){
fs.writeFileSync('CarrierProbe.lean','import Mathlib.Combinatorics.Enumerative.Composition\n#print axioms Composition\n#print axioms Composition.blocks\n#print axioms Composition.blocks_pos\n#print axioms Composition.blocks_sum\n#print axioms Composition.blocksFun\n#print axioms Composition.sizeUpTo\n');process.exit(0);}
const decls=observed?JSON.parse(fs.readFileSync(observed,'utf8')):null;
const head='import '+module+'\nimport '+candidates.sourceModules[module]+'\nimport Lean.Util.CollectAxioms\nopen Lean Elab Command\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n'+
'partial def depPath (env : Environment) (target : Name) (seen : NameSet) (queue : List Name) : Bool :=\n'+
'  match queue with\n  | [] => false\n  | n :: ns =>\n    if n == target then true\n    else if seen.contains n then depPath env target seen ns\n    else\n      let next := match env.find? n with\n        | none => []\n        | some c => c.type.getUsedConstants.toList ++ ((c.value? true).map (fun v => v.getUsedConstants.toList)).getD []\n      depPath env target (seen.insert n) (next ++ ns)\n';
const selected=groups[module].filter(n=>(!only||n===only)&&(mode==='probe'||(Array.isArray(decls?.[n])&&(mode==='raw'?decls[n].length===0:decls[n].length>0))));assert.ok(selected.length,'no candidates in this mode');
const body=selected.map(n=>{
const src=candidates.sourceMap[n],dst='Peanlib.'+module+'.exact_'+n;
return `run_cmd liftTermElabM do
  let env ← getEnv
  let src := \`${src}
  let dst := \`${dst}
  let some (.thmInfo raw) := env.find? src | throwError "missing actual original source"
  let some (.thmInfo clean) := env.find? dst | throwError "missing saved native proof"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst dst lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let depsQueue := clean.type.getUsedConstants.toList ++ clean.value.getUsedConstants.toList
${module==='SameCycleDirectional'?"  unless depPath env `ReplayModulo.exportedNegative {} depsQueue do throwError \"canonical exponent PA arithmetic absent\"\n  unless depPath env `ReplayExponent.exportedNegative {} depsQueue do throwError \"direct exponent PA proof absent\"\n":n.startsWith('apply_')?"  unless depPath env `ReplayExponent.exportedNegative {} depsQueue do throwError \"direct additive exponent commutation PA proof absent\"\n":"  unless depPath env `ReplayModulo.exportedNegative {} depsQueue do throwError \"modular PA residue proof absent\"\n  unless depPath env `ReplayMulAdd.exportedNegative {} depsQueue do throwError \"arbitrary exponent modulus-multiple PA proof absent\"\n"}
  if depPath env src {} depsQueue then throwError "original theorem used transitively including opaque values"
  unless (← collectAxioms dst).isEmpty do throwError "saved proof axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual original source type mismatch"
`+(mode==='probe'?`  IO.println ((toJson ("${n}",rawDeps)).compress)
`:mode==='raw'?`  unless rawDeps.isEmpty do throwError "raw source dependencies nonempty"
  let checked := dst ++ \`freshRaw
  addDecl (.thmDecl {name:=checked,levelParams:=raw.levelParams,type:=raw.type,value:=proofExpr})
  unless (← collectAxioms checked).isEmpty do throwError "fresh raw theorem axioms"
  IO.println ((toJson rawDeps).compress)
`:`  unless rawDeps == #[${decls[n].map(x=>JSON.stringify(x)).join(',')}] do throwError "raw source dependency mismatch"
  let assignment := Expr.letE \`checked raw.type proofExpr (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "fresh raw typed assignment rejected"
  IO.println ((toJson rawDeps).compress)
`)+`#print axioms ${dst}
`;
}).join('\n');
fs.writeFileSync(module+'-'+mode+(only?'-'+only.replaceAll(/[^a-zA-Z0-9_-]/g,'_'):'')+'.lean',head+body);
