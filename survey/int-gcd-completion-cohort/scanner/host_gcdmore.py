import json,pathlib,subprocess,os,time,collections
P=pathlib.Path.cwd();w=P/'gcd-int-completion/auto';host=P/'gcd-int-completion/host';build=P/'modeq-next/.build';lean=P/'toolchains/lean-4.33.1-linux/bin/lean'
env=dict(os.environ);env['PATH']=str(lean.parent)+':'+env['PATH'];ml=subprocess.check_output(['lake','env','printenv','LEAN_PATH'],cwd=P/'mathlib-pinned',env=env,text=True).strip()
he=dict(env);he['LEAN_PATH']=ml+':'+str(P/'peanis-pinned/.lake/build/lib/lean')+':'+str(build)
re=dict(env);re['LEAN_PATH']=str(build)
base=(P/'peanlib-public/survey/int-tranche-one/host/IntTrancheReplays.lean').read_text().split('\nnamespace Replay_')[0]
ext=(P/'peanlib-public/survey/int-tranche-two/replays/int_two_square_eq_iff.lean').read_text().split('\nnamespace Replay\n')[0]
imports=(P/'abs-next/ScanAbs.lean').read_text().split('import AbsTypeScanner')[0]
rows=json.loads((w/'proposals.json').read_text());groups=collections.defaultdict(list)
for r in rows:groups[r['id']].append(r)
def compile(path,out,e):
 args=[lean,'--root='+str(host)]
 if out:args+=['-o',out]
 args+=[path]
 a=subprocess.run(args,capture_output=True,text=True,env=e,timeout=240)
 path.with_suffix('.audit.txt').write_text(a.stdout+a.stderr)
 return a.returncode
pending=True
while pending:
 pending=False
 for id,rs in groups.items():
  suf=id.removeprefix('gcdmore_upstream_') if rs[0].get('upstream') else id.split('_')[-1];replay=host/f'GcdMoreReplay_{suf}.lean';port=host/f'GcdMorePort_{suf}.lean'
  if port.with_suffix('.audit.txt').exists() and all('exact zero-axiom: '+r['source'] in port.with_suffix('.audit.txt').read_text() for r in rs):continue
  if not rs[0].get('upstream') and not (w/'evidence'/f'{id}.json').exists():pending=True;continue
  raw=((P/'peanlib-public/survey/pnat-gcd/receipts'/rs[0]['upstream']/'Replay.lean') if rs[0].get('upstream') else (w/'raw-replays'/f'{id}.lean')).read_text();raw=raw.split('\nend Replay\n')[0]+'\nend Replay\n';i=raw.index('\nnamespace Replay\n');assert raw[:i] in (base,ext),(id,len(raw[:i]));ns='Replay_'+id
  replay.write_text('import IntMoreReplays\n'+raw[i:].replace('\nnamespace Replay\n','\nnamespace '+ns+'\n').replace('\nend Replay\n','\nend '+ns+'\n'))
  checks='\nopen Lean Meta Elab Command in\nrun_cmd liftTermElabM do\n'
  for r in rs:
   checks+=f'  let s ← getConstInfo ``{r["source"]}\n  let t ← getConstInfo ``Peanlib.SignedMagnitude.{r["alias"]}\n  unless ← isDefEq s.type t.type do throwError "Type mismatch: {r["source"]}"\n  let ax ← collectAxioms ``Peanlib.SignedMagnitude.{r["alias"]}\n  unless ax.isEmpty do throwError "Axioms in {r["source"]}: {{ax}}"\n  logInfo "exact zero-axiom: {r["source"]}"\n'
  replayname=f'GcdMoreReplay_{suf}'
  port.write_text(imports+f'import IntGcdMoreSupport\nimport {replayname}\nimport Lean.Util.CollectAxioms\nset_option maxRecDepth 20000\nset_option maxHeartbeats 0\nnamespace Peanlib.SignedMagnitude\nopen Peanlib.SignedEncoding Peanlib.SignedDiv Peanlib.SignedCongr Peanlib.Compare\n'+'\n\n'.join(r['theorem'] for r in rs)+'\nend Peanlib.SignedMagnitude\n'+checks)
  t=time.monotonic()
  a=compile(replay,build/(replay.stem+'.olean'),re)
  b=compile(port,build/(port.stem+'.olean'),he) if a==0 else 1
  if a==b==0: print('host exact',id,len(rs),round(time.monotonic()-t,2),flush=True)
  else:
   print('host failed',id,a,b,flush=True); print((replay if a else port).with_suffix('.audit.txt').read_text()[:2400],flush=True)
 if pending:
  if (w/'verify-summary.json').exists():break
  time.sleep(1)
