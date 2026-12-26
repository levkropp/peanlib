import os,subprocess,json,time,pathlib,hashlib,shutil,re,statistics
P=pathlib.Path.home()/'peanlib';R=pathlib.Path(__file__).resolve().parent
env={**os.environ,'MATHLIB_ROOT':str(pathlib.Path.home()/'landau-windows/lean/.lake/packages/mathlib'),'MATHLIB_WORKSPACE':str(pathlib.Path.home()/'landau-windows/lean'),'LEAN_PATH':'','LEAN_SRC_PATH':'','ELAN_TOOLCHAIN':'leanprover/lean4:v4.33.1'}
lean=pathlib.Path.home()/'.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean.exe'
def run(cmd,cwd,e):
 t=time.perf_counter();p=subprocess.run([str(a) for a in cmd],cwd=cwd,env=e,capture_output=True,timeout=180);dt=time.perf_counter()-t
 assert p.returncode==0 and not p.stderr,(cmd,p.returncode,p.stdout[-800:],p.stderr[-500:])
 return p,dt
def sha(b):return hashlib.sha256(b).hexdigest()
def dig(f):return sha(f.read_bytes())
def txt(b):return b.decode('utf8').replace('\r\n','\n')
def read(f):return txt(f.read_bytes())
def expected_log(n):return "'"+n+"' does not depend on any axioms\n"
mathpath=txt(run(['node','--input-type=module','-e',"import {checkout,environment} from './survey/workspace.mjs';console.log(environment(checkout(),false).LEAN_PATH)"],P,env)[0].stdout).strip()
version=txt(run([lean,'--version'],R,env)[0].stdout).strip();assert '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version
ledger=json.loads((P/'sources/scope-evidence.json').read_text(encoding='utf8'))['entries']
groups=['list-vector-indexes','list-rotate-slow']
results=[]
for ix,cohort in enumerate(groups):
 relative=f'survey/finite-data/{cohort}/receipt/GroupedPort.lean'
 xs=[x for x in ledger if x.get('paCertificate') and x['paCertificate'].get('exact_import') and x['paCertificate']['exact_import']['comparison_path']==relative]
 assert xs
 source=P/relative;src=source.parent
 for x in xs:
  e=x['paCertificate']['exact_import'];assert dig(source)==e['comparison_sha256']
  assert dig(P/e['fresh_import_path'])==e['fresh_import_sha256']
 receipt=xs[0]['paCertificate']
 assert all(x['paCertificate']['replay_sha256']==receipt['replay_sha256'] and x['paCertificate']['proof_sha256']==receipt['proof_sha256'] and x['paCertificate']['task_sha256']==receipt['task_sha256'] for x in xs)
 replay=P/receipt['replay_path']; proof=P/receipt['proof_path']; task=P/receipt['task_path']; evidence=P/receipt['evidence_path']
 for k,f in [('replay',replay),('proof',proof),('task',task)]:assert dig(f)==receipt[k+'_sha256']
 ev=json.loads(evidence.read_text(encoding='utf8')); expected_replay=ev['standalone'].replace('\r\n','\n')
 port=read(source)
 order=re.findall(r'^#print axioms (Peanlib\.ScopeListSum\.scopeExact_[A-Za-z0-9_]+)\s*$',port,flags=re.M)
 by_proof={x['paCertificate']['exact_import']['theorem']:x for x in xs}
 assert len(order)==len(xs) and set(order)==set(by_proof)
 port_log=''.join(expected_log(n) for n in order)
 expected_by_proof={}
 fresh_files=[]; blocks={};head=None
 for mode,name in [('raw','GroupedFreshRaw'),('normalized','GroupedFreshNormalized')]:
  f=src/(name+'.lean')
  if not f.exists():continue
  log=read(src/(name+'.lean.log')); fresh_files.append((name,f,log))
  lines=log.strip().split('\n');assert len(lines)%2==0
  for i in range(0,len(lines),2):
   m=re.fullmatch(r"'([^']+)' does not depend on any axioms",lines[i+1]);assert m
   pn=m.group(1); deps=json.loads(lines[i]);x=by_proof[pn]['paCertificate']['exact_import']
   assert deps==x['source_type_axioms'] and (bool(deps)==(mode=='normalized'))
   expected_by_proof[pn]=lines[i]+'\n'+lines[i+1]+'\n'
  text=read(f)
  first=text.index('run_cmd liftTermElabM do\n')
  if head is None:head=text[:first]
  else:assert head==text[:first]
  chunks=text[first:].split('run_cmd liftTermElabM do\n')[1:]
  for x in chunks:
   match=re.search(r'#print axioms (Peanlib\.ScopeListSum\.scopeExact_[A-Za-z0-9_]+)\s*$',x.strip());assert match
   pn=match.group(1)
   a=x.index('  if peanlibSourceOccurs env source clean.value.getUsedConstants.toList then throwError')
   b=x.index('  IO.println (toJson rawDeps).compress',a)
   # Exactly the existing mode=probe branch, common actual type check and
   # axiom lines; strip only the later mode-specific fresh obligations.
   block='run_cmd liftTermElabM do\n'+x[:a]+x[b:]
   blocks[pn]=block.strip()+'\n'
 assert set(blocks)==set(order)==set(expected_by_proof)
 probe_body='\n'.join(blocks[n] for n in order)
 probe=head+probe_body
 probe_log=''.join(expected_by_proof[n] for n in order)
 # In the existing mandatory Port stock process: retain all theorem source
 # bodies and original clean audits, append same probe blocks. No extra
 # helper declaration is introduced because classification does not use it.
 inline='import Lean.Util.CollectAxioms\n'+port+'\nopen Lean Meta Elab Command\nset_option linter.unusedVariables false\n'+probe_body
 base=R/cohort/'baseline';base.mkdir(parents=True,exist_ok=True)
 for f,n in [(replay,'Replay.lean'),(proof,'proof.json'),(task,'task.json'),(evidence,'evidence.json')]:shutil.copyfile(f,base/n)
 p,s=run([lean,'-M','3072','--root=.','-o','Replay.olean','Replay.lean'],base,env)
 assert txt(p.stdout)==expected_replay
 (base/'Replay.log').write_bytes(p.stdout)
 pinned={f.name:dig(f) for f in base.iterdir() if f.is_file()}
 (base.parent/'baseline-manifest.json').write_text(json.dumps(pinned,indent=2),encoding='utf8')
 for variant in (['legacy','inline'] if ix==0 else ['inline','legacy']):
  start=time.perf_counter();d=base.parent/variant;d.mkdir(exist_ok=True)
  host={**env,'LEAN_PATH':str(d)+os.pathsep+str(base)+os.pathsep+mathpath}
  assert {f.name:dig(f) for f in base.iterdir() if f.is_file()}==pinned
  (d/'GroupedPort.lean').write_bytes((port if variant=='legacy' else inline).encode())
  p,dt=run([lean,'-M','3072','--root=.','-o','GroupedPort.olean','GroupedPort.lean'],d,host)
  (d/'GroupedPort.log').write_bytes(p.stdout)
  assert txt(p.stdout)==(port_log if variant=='legacy' else port_log+probe_log)
  timings={'port_s':dt}
  if variant=='legacy':
   (d/'TypeProbe.lean').write_bytes(probe.encode())
   p,dt=run([lean,'-M','3072','TypeProbe.lean'],d,host)
   (d/'TypeProbe.log').write_bytes(p.stdout)
   assert txt(p.stdout)==probe_log
   timings['probe_s']=dt
  else:timings['probe_s']=0
  saved_port=dig(d/'GroupedPort.olean')
  for n,f,log in fresh_files:
   shutil.copyfile(f,d/(n+'.lean'))
   p,dt=run([lean,'-M','3072',n+'.lean'],d,host)
   (d/(n+'.log')).write_bytes(p.stdout)
   assert txt(p.stdout)==log
   assert dig(d/(n+'.lean'))==dig(f) and dig(d/'GroupedPort.olean')==saved_port
   timings[n+'_s']=dt
  assert {f.name:dig(f) for f in base.iterdir() if f.is_file()}==pinned
  row={'cohort':cohort,'variant':variant,'sources':len(order),'raw':sum(1 for v in expected_by_proof.values() if v.startswith('[]\n')),'normalized':sum(1 for v in expected_by_proof.values() if not v.startswith('[]\n')),'proof_bytes':proof.stat().st_size,'common_stock_replay_s':s,'host_wall_s':time.perf_counter()-start,'host_process_sum_s':sum(timings.values()),'total_including_common_s':s+sum(timings.values()),'stages':timings,'port_source_sha256':dig(d/'GroupedPort.lean'),'port_object_sha256':saved_port,'observed_type_probe_sha256':sha(probe_log.encode()),'fresh_source_sha256':{n:dig(d/(n+'.lean')) for n,_,_ in fresh_files},'fresh_logs_sha256':{n:dig(d/(n+'.log')) for n,_,_ in fresh_files}}
  results.append(row);print(json.dumps(row),flush=True)
  (R/'results.json').write_text(json.dumps(results,indent=2),encoding='utf8')
