import json,pathlib,subprocess,os,time
P=pathlib.Path.cwd();w=P/'zmod-power-coprime-next/auto';host=P/'zmod-power-coprime-next/host';build=P/'signed-bit-next/.build';lean=P/'toolchains/lean-4.33.1-linux/bin/lean'
env=dict(os.environ);env['PATH']=str(lean.parent)+':'+env['PATH'];ml=subprocess.check_output(['lake','env','printenv','LEAN_PATH'],cwd=P/'mathlib-pinned',env=env,text=True).strip();env['LEAN_PATH']=ml+':'+str(P/'peanis-pinned/.lake/build/lib/lean')+':'+str(build)
rows=json.loads((w/'proposals.json').read_text())
pending=True
while pending:
 pending=False
 for r in rows:
  id=r['id'];suf=id.split('_')[-1];name=r['source'];alias=r['alias'];normal=bool(r['normalizedType'])
  f=host/(('ZModPowerCoprimeNormalFresh_' if normal else 'ZModPowerCoprimeRawFresh_')+alias+'.lean');a=f.with_suffix('.audit.txt')
  if a.exists():continue
  log=host/f'ZModPowerCoprimePort_{suf}.audit.txt'
  if not log.exists() or 'exact zero-axiom: '+name not in log.read_text():pending=True;continue
  common=f'''import ZModPowerCoprimePort_{suf}
import Lean.Util.CollectAxioms
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `{name}
  let proof := `Peanlib.ZModInt.{alias}
  let some (.thmInfo raw) := env.find? source | throwError "source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "source theorem used as proof"
  unless clean.value.getUsedConstants.contains `Replay_{id}.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependencies"
  let mut rawDeps : Array Name := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax do rawDeps := rawDeps.push ax
  let .ok true := Kernel.isDefEq env {{}} raw.type clean.type | throwError "kernel exact type conversion failed"
'''
  if normal:
   tail=f'''  unless rawDeps == #[{','.join('`'+d for d in r['rawDeps'])}] do throwError "unexpected raw source dependency: {{rawDeps}}"
  let assignment := Expr.letE `checked raw.type (mkConst proof) (.bvar 0) false
  let .ok _ := Kernel.check env {{}} assignment | throwError "kernel typed raw assignment rejected"
  logInfo m!"normalized exact zero-axiom: {{source}}; raw source type dependencies: {{rawDeps}}"
'''
  else:
   tail=f'''  unless rawDeps.isEmpty do throwError "raw source type has axiom dependencies: {{rawDeps}}"
  let checked := `Peanlib.ZModInt.checked_{alias}
  addDecl (.thmDecl {{name := checked, levelParams := raw.levelParams, type := raw.type, value := .const proof []}})
  unless (← collectAxioms checked).isEmpty do throwError "raw source declaration has axioms"
  logInfo m!"raw exact zero-axiom: {{source}}; source type dependencies: {{rawDeps}}"
'''
  f.write_text(common+tail)
  x=subprocess.run([lean,f],env=env,capture_output=True,text=True,timeout=180);a.write_text(x.stdout+x.stderr);print('fresh',name,normal,x.returncode,flush=True)
  if x.returncode:print(x.stdout+x.stderr,flush=True)
 if pending:
  if (w/'verify-summary.json').exists() and len(list(host.glob('ZModPowerCoprimePort_*.audit.txt')))>=len({r['id'] for r in rows}):break
  time.sleep(1)
