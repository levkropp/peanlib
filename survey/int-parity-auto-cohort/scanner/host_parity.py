import json,pathlib,subprocess,os,time,sys,collections
P=pathlib.Path.cwd();w=P/'parity-next/auto';host=P/'parity-next/host';build=P/'modeq-next/.build'
lean=P/'toolchains/lean-4.33.1-linux/bin/lean'
env=dict(os.environ);env['PATH']=str(lean.parent)+':'+env['PATH'];base=str(build)
ml=subprocess.check_output(['lake','env','printenv','LEAN_PATH'],cwd=P/'mathlib-pinned',env=env,text=True).strip()
hostenv=dict(env);hostenv['LEAN_PATH']=ml+':'+str(P/'peanis-pinned/.lake/build/lib/lean')+':'+base
replayenv=dict(env);replayenv['LEAN_PATH']=base
prefix=(P/'peanlib-public/survey/int-tranche-two/replays/int_two_square_eq_iff.lean').read_text().split('\nnamespace Replay\n')[0]
baseprefix=(P/'peanlib-public/survey/int-tranche-one/host/IntTrancheReplays.lean').read_text().split('\nnamespace Replay_')[0]
rows=json.loads((w/'proposals.json').read_text());groups=collections.defaultdict(list)
for r in rows:groups[r['id']].append(r)
def compile(path,compileto,e):
 args=[lean,'--root='+str(host)]
 if compileto:args+=['-o',compileto]
 args+=[path]
 a=subprocess.run(args,capture_output=True,text=True,env=e,timeout=180)
 path.with_suffix('.audit.txt').write_text(a.stdout+a.stderr)
 return a.returncode
pending=True
while pending:
 pending=False
 for id,rs in groups.items():
  nm=id.split('_')[-1];replay=host/f'ParityReplay_{nm}.lean';port=host/f'ParityPort_{nm}.lean';fresh=host/f'ParityFresh_{nm}.lean'
  if fresh.with_suffix('.audit.txt').exists():continue
  if not (w/'evidence'/f'{id}.json').exists():pending=True;continue
  raw=(w/'raw-replays'/f'{id}.lean').read_text();i=raw.index('\nnamespace Replay\n');assert raw[:i] in (prefix,baseprefix), (id,len(raw[:i]),len(prefix));ns='Replay_'+id
  replay.write_text('import IntMoreReplays\n'+raw[i:].replace('\nnamespace Replay\n','\nnamespace '+ns+'\n').replace('\nend Replay\n','\nend '+ns+'\n'))
  checks='\nopen Lean Meta Elab Command in\nrun_cmd liftTermElabM do\n'
  for r in rs:
   checks+=f'  let s ← getConstInfo ``{r["source"]}\n  let t ← getConstInfo ``Peanlib.SignedDiv.{r["alias"]}\n  unless ← isDefEq s.type t.type do throwError "Type mismatch: {r["source"]}"\n  let ax ← collectAxioms ``Peanlib.SignedDiv.{r["alias"]}\n  unless ax.isEmpty do throwError "Axioms in {r["source"]}: {{ax}}"\n  logInfo "exact zero-axiom: {r["source"]}"\n'
  port.write_text(f'import IntDivGraph\nimport Mathlib.Algebra.Ring.Int.Parity\nimport Mathlib.Algebra.Group.Int.Even\nimport ParityReplay_{nm}\nimport Lean.Util.CollectAxioms\nnamespace Peanlib.SignedDiv\nopen Peanlib.SignedEncoding Peanlib.SignedCongr\n'+'\n\n'.join(r['theorem'] for r in rs)+'\nend Peanlib.SignedDiv\n'+checks)
  fresh.write_text(f'import ParityPort_{nm}\n'+checks)
  t=time.monotonic()
  a=compile(replay,build/(replay.stem+'.olean'),replayenv)
  b=compile(port,build/(port.stem+'.olean'),hostenv) if a==0 else 1
  c=compile(fresh,None,hostenv) if b==0 else 1
  if a==b==c==0:
   print('fresh exact',id,len(rs),round(time.monotonic()-t,2),flush=True)
  else:
   print('failed host',id,a,b,c,flush=True)
   if a or b:
    log=(replay if a else port).with_suffix('.audit.txt');print(log.read_text()[:1500],flush=True)
   else: print(fresh.with_suffix('.audit.txt').read_text()[:1500],flush=True)
 if pending:
  if (w/'verify-summary.json').exists():break
  time.sleep(1)
