import json,pathlib,subprocess,os,time,collections
P=pathlib.Path.cwd();w=P/'order-dvd-next/auto';host=P/'order-dvd-next/host';build=P/'modeq-next/.build';lean=P/'toolchains/lean-4.33.1-linux/bin/lean'
env=dict(os.environ);env['PATH']=str(lean.parent)+':'+env['PATH']
ml=subprocess.check_output(['lake','env','printenv','LEAN_PATH'],cwd=P/'mathlib-pinned',env=env,text=True).strip()
env['LEAN_PATH']=ml+':'+str(P/'peanis-pinned/.lake/build/lib/lean')+':'+str(build)
rows=json.loads((w/'proposals.json').read_text());groups=collections.defaultdict(list)
for r in rows:groups[r['id']].append(r)
pending=True
while pending:
 pending=False
 for id,rs in groups.items():
  suffix=id.split('_')[-1];path=host/f'OrderDvdRawFresh_{suffix}.lean';audit=path.with_suffix('.audit.txt')
  if audit.exists():continue
  f=host/f'OrderDvdFresh_{suffix}.audit.txt'
  if not f.exists() or not all('exact zero-axiom: '+r['source'] in f.read_text() for r in rs):pending=True;continue
  pairs=',\n    '.join(f'(`{r["source"]}, `Peanlib.SignedDiv.{r["alias"]}, `Peanlib.SignedDiv.checked_{r["alias"]})' for r in rs)
  src=f'''import OrderDvdPort_{suffix}
import Lean.Util.CollectAxioms
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let pairs : Array (Name × Name × Name) := #[{pairs}]
  for (source, proof, checked) in pairs do
    let env ← getEnv
    let some (.thmInfo raw) := env.find? source | throwError "source missing"
    let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
    if clean.value.getUsedConstants.contains source then throwError "source theorem used as proof"
    unless clean.value.getUsedConstants.contains `Replay_{id}.exportedNegative do throwError "unconditional PA replay export missing"
    unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependencies"
    let mut rawDeps : Array Name := #[]
    for c in raw.type.getUsedConstants do
      for ax in ← collectAxioms c do
        unless rawDeps.contains ax do rawDeps := rawDeps.push ax
    unless rawDeps.isEmpty do throwError "raw source type axiom dependencies: {{rawDeps}}"
    let .ok true := Kernel.isDefEq env {{}} raw.type clean.type | throwError "kernel exact type conversion failed"
    addDecl (.thmDecl {{name := checked, levelParams := raw.levelParams, type := raw.type, value := .const proof []}})
    unless (← collectAxioms checked).isEmpty do throwError "raw source declaration depends on axioms"
    logInfo m!"raw exact zero-axiom: {{source}}; source type dependencies: {{rawDeps}}"
'''
  path.write_text(src)
  a=subprocess.run([lean,path],capture_output=True,text=True,env=env,timeout=180)
  audit.write_text(a.stdout+a.stderr)
  print('raw fresh',id,len(rs),a.returncode,flush=True)
  if a.returncode: print(a.stdout+a.stderr,flush=True)
 if pending:
  if (w/'verify-summary.json').exists() and len(list(host.glob('OrderDvdFresh_*.audit.txt')))==len(groups):break
  time.sleep(1)
