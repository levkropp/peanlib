import pathlib,json,re
w=pathlib.Path(__file__).parent; root=w; rows=json.loads((w/'proposals.json').read_text())
deps={}
for line in (w/'RawTypeAudit.txt').read_text().splitlines():
 if line.startswith('RAW_TYPE '):
  name,d=line[len('RAW_TYPE '):].rsplit(': ',1);deps[name]=[] if d=='[]' else d.strip('[]').split(', ')
for r in rows:
 name=r['source'];a=r['alias'];r['rawDeps']=deps[name];r['normalizedType']=bool(deps[name])
 primary='Replay'
 if name.startswith('_private.'):
  pref,ix,tail=name.rsplit('.',2)
  nameExpr=f'(Name.str (Name.num `{pref} {ix}) "{tail}")'
 else:nameExpr='`'+name
 nameCheck=(f'  unless ("`" ++ source.toString) == "`{name}" do throwError "private source canonical kernel name mismatch"\n' if name.startswith('_private.') else '')
 f=root/f'QuadFresh_{a}.lean'
 f.write_text(f'''import QuadPort_{a}
import Lean.Util.CollectAxioms
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let source := {nameExpr}
{nameCheck}  let proof := `Peanlib.CheckedQuadPort.{a}
  let some (.thmInfo raw) := env.find? source | throwError "source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "source theorem used as proof"
  unless clean.value.getUsedConstants.contains `{primary}.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependencies"
  let mut rawDeps : Array Name := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax do rawDeps := rawDeps.push ax
  let .ok true := Kernel.isDefEq env {{}} raw.type clean.type | throwError "kernel exact type conversion failed"
'''+(f'''  unless rawDeps == #[{','.join('`'+d for d in r['rawDeps'])}] do throwError "unexpected raw source dependency: {{rawDeps}}"
  let assignment := Expr.letE `checked raw.type (mkConst proof) (.bvar 0) false
  let .ok _ := Kernel.check env {{}} assignment | throwError "kernel typed raw assignment rejected"
  logInfo m!"normalized exact zero-axiom: {{source}}; raw source type dependencies: {{rawDeps}}"
''' if r['normalizedType'] else f'''  unless rawDeps.isEmpty do throwError "raw source type has axiom dependencies: {{rawDeps}}"
  let checked := `Peanlib.CheckedQuadPort.checked_{a}
  addDecl (.thmDecl {{name := checked, levelParams := raw.levelParams, type := raw.type, value := .const proof []}})
  unless (← collectAxioms checked).isEmpty do throwError "raw source declaration has axioms"
  logInfo m!"raw exact zero-axiom: {{source}}; source type dependencies: {{rawDeps}}"
'''))
(w/'proposals.json').write_text(json.dumps(rows,indent=2))
