import os,subprocess,json,time,pathlib,hashlib,shutil,re,sys,stat
P=pathlib.Path(r'C:\Users\Med\peanlib');R=pathlib.Path(__file__).resolve().parent
mathroot=pathlib.Path(r'C:\Users\Med\landau-windows\lean\.lake\packages\mathlib');workspace=mathroot.parent.parent.parent
env={**os.environ,'LEAN_PATH':'','LEAN_SRC_PATH':'','MATHLIB_ROOT':str(mathroot),'MATHLIB_WORKSPACE':str(workspace)}
def run(cmd,cwd,e):
 t=time.perf_counter();p=subprocess.run(cmd,cwd=cwd,env=e,capture_output=True,timeout=300);dt=time.perf_counter()-t
 assert p.returncode==0 and not p.stderr,(cmd,p.returncode,p.stdout[-500:],p.stderr[-500:])
 return p,dt
def txt(b):return b.decode('utf8').replace('\r\n','\n')
def sha(b):return hashlib.sha256(b).hexdigest()
def dig(f):
 with f.open('rb') as h: return hashlib.file_digest(h,'sha256').hexdigest()
def norm(b):return re.sub(r'^.*?[\\/]([^\\/\n]+\.lean:)',r'\1',txt(b).strip(),flags=re.M)
def jsonhash(x):return sha(json.dumps(x,sort_keys=True,separators=(',',':')).encode())
def identity(f):
 s=f.stat();return [str(f),s.st_size,s.st_mtime_ns,s.st_dev,s.st_ino]
mathpath=txt(run(['node','--input-type=module','-e',"import {checkout,environment} from './survey/workspace.mjs';console.log(environment(checkout(),false).LEAN_PATH)"],P,env)[0].stdout).strip()
exe=pathlib.Path(txt(run(['elan','which','lean'],R,env)[0].stdout).strip()).resolve()
version=txt(run([str(exe),'--version'],R,env)[0].stdout).strip()
assert version.startswith('Lean (version 4.33.1,') and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version
hostenv={**env,'LEAN_PATH':mathpath}
out=R/'support-cache-profile-v2';out.mkdir(exist_ok=True)
# Official stock import closure, not a regex approximation to transitive deps.
# Direct imports are deliberately fixed per allowlisted support module below.
roots=['Init','Lean.Elab.Command','Lean.Util.CollectAxioms','Mathlib.NumberTheory.PellMatiyasevic']
deps_result,deps_s=run([str(exe),'-M','3072','--run',str(R/'Deps.lean'),*roots],R,hostenv)
(out/'external-import-closure.tsv').write_bytes(deps_result.stdout)
modules={}
for line in txt(deps_result.stdout).splitlines():
 name,path=line.split('\t'); f=pathlib.Path(path).resolve()
 assert f.exists() and name not in modules
 modules[name]=f
files=set([exe,*exe.parent.glob('*.dll'),workspace/'lake-manifest.json'])
for f in modules.values():
 files.add(f)
 for suffix in ['.olean.private','.olean.server','.ir','.ir.sig','.ilean']:
  side=f.with_suffix(suffix)
  if side.exists():files.add(side)
files=sorted({f.resolve() for f in files},key=str)
start=time.perf_counter()
external=[{'identity':identity(f),'sha256':dig(f)} for f in files]
hash_s=time.perf_counter()-start
external_key=jsonhash({'lean_version':version,'roots':roots,'names':[(m,str(f)) for m,f in modules.items()],'files':external,'mathlib_revision':'0df444a360eaa60ab8c11dca51a86af692955474','search_path':mathpath})
(out/'external-manifest.json').write_text(json.dumps({'key':external_key,'version':version,'roots':roots,'modules':len(modules),'files':external,'bytes':sum(x['identity'][1] for x in external),'closure_s':deps_s,'hash_s':hash_s},indent=2),encoding='utf8')
print(json.dumps({'external_setup_s':deps_s+hash_s,'modules':len(modules),'files':len(files),'bytes':sum(x['identity'][1] for x in external)}),flush=True)
def guard_external(full=False):
 # Same-process cache only, unchanged external build file identities before/after
 # each handoff. Full content hashes at beginning and end. This assumes the
 # ordinary stock verification threat model (no hostile concurrent filesystem
 # actor able to mutate and restore an imported object mid-process).
 assert [identity(f) for f in files]==[x['identity'] for x in external],'external build identity changed'
 if full:
  assert [dig(f) for f in files]==[x['sha256'] for x in external],'external build bytes changed'
guard_external()
specs=[
('checked-quadratic-pell-parameter-cohort',['PellGraphHost','PellRecurrenceSupport','QuadDifference','PellParameterSupport']),
('checked-quadratic-pell-recurrence-cohort',['PellGraphHost','PellRecurrenceSupport']),
('checked-quadratic-pell-invariant-cohort',['PellGraphHost','PellRecurrenceSupport','QuadDifference','PellInvariantSupport'])]
allow={
'PellGraphHost':(['Lean.Elab.Command','Lean.Util.CollectAxioms'],[]),
'PellRecurrenceSupport':(['PellGraphHost','Mathlib.NumberTheory.PellMatiyasevic','Lean.Util.CollectAxioms'],['PellGraphHost']),
'QuadDifference':([],[]),
'PellParameterSupport':(['PellRecurrenceSupport','QuadDifference'],['PellRecurrenceSupport','QuadDifference']),
'PellInvariantSupport':(['PellRecurrenceSupport','QuadDifference'],['PellRecurrenceSupport','QuadDifference'])}
def actual_imports(source):
 # Fixed known source allowlist, not a general Lean import parser.
 return re.findall(r'^import ([A-Za-z0-9_.]+)\s*$',source.decode('utf8'),flags=re.M)
def key_for(mod,source,depkeys):
 assert mod in allow
 direct,local=allow[mod]
 assert actual_imports(source)==direct,'support import mismatch (Replay or unknown import forbidden)'
 assert set(depkeys)==set(local),'local dependency key mismatch'
 return jsonhash({'external':external_key,'module':mod,'source_sha256':sha(source),'direct_imports':direct,'local':depkeys,'command_options':['-M','3072','--root=.','-o']})
def object_record(mod,source,keys,object_bytes,log):
 return {'key':key_for(mod,source,keys),'source':source,'source_sha':sha(source),'object':object_bytes,'object_sha':sha(object_bytes),'log':log,'deps':dict(keys)}
def install(rec,mod,source,keys,d):
 assert rec['key']==key_for(mod,source,keys) and rec['source']==source and sha(rec['source'])==rec['source_sha'],'cache key/source mismatch'
 assert sha(rec['object'])==rec['object_sha'] and rec['deps']==keys,'cache object or deps mismatch'
 artifacts=[(d/(mod+suffix),b) for suffix,b in [('.lean',source),('.olean',rec['object']),('.log',rec['log'])]]
 if any(f.exists() for f,_ in artifacts):raise FileExistsError('destination already exists')
 installed=[]
 try:
  for f,b in artifacts:
   with f.open('xb') as h:h.write(b)
   installed.append(f)
   assert f.read_bytes()==b
 except Exception:
  for f in installed:f.unlink()
  raise
# Authorize actual source bytes from checked immutable files; cache keys still
# bind exact content and any changed source gets a miss, never old proof credit.
baseline={}
for label,chain in specs:
 src=P/'survey'/label/'evidence'; d=out/label/'replay';d.mkdir(parents=True,exist_ok=True)
 for f in ['task.json','proof.json','Replay.lean','evidence.json']:shutil.copyfile(src/f,d/f)
 rec=json.loads((d/'evidence.json').read_text(encoding='utf8'))
 assert rec['sha256']['task']==dig(d/'task.json') and rec['sha256']['proof']==dig(d/'proof.json') and rec['sha256']['replay']==dig(d/'Replay.lean') and rec['theory']=='pa'
 p,dt=run([str(exe),'-M','3072','--root=.','-o','Replay.olean','Replay.lean'],d,env)
 assert p.stdout.count(b'does not depend on any axioms')==6 and txt(p.stdout)==rec['standalone'].replace('\r\n','\n')
 (d/'Replay.log').write_bytes(p.stdout)
 baseline[label]={'path':d,'sha':{f.name:dig(f) for f in d.iterdir() if f.is_file()},'standalone_s':dt}
print(json.dumps({'standalone':{k:v['standalone_s'] for k,v in baseline.items()}}),flush=True)
cache={}; results=[]
for variant in ['fresh','cache']:
 for label,chain in specs:
  begin=time.perf_counter();src=P/'survey'/label/'evidence';d=out/label/variant;d.mkdir(exist_ok=True)
  if variant=='cache':guard_external()
  b=baseline[label];assert {f.name:dig(f) for f in b['path'].iterdir() if f.is_file()}==b['sha']
  localenv={**env,'LEAN_PATH':str(d)+os.pathsep+str(b['path'])+os.pathsep+mathpath}
  keys={};stages={};hits=[]
  for mod in chain:
   start=time.perf_counter();source=(src/(mod+'.lean')).read_bytes()
   children={n:keys[n] for n in allow[mod][1]}
   assert all(dig(d/(n+'.olean'))==v['object_sha256'] for n,v in children.items())
   key=key_for(mod,source,children)
   if variant=='cache' and key in cache:
    install(cache[key],mod,source,children,d);log=cache[key]['log'];hits.append(mod)
   else:
    (d/(mod+'.lean')).write_bytes(source)
    # Cacheable support never receives receipt-dependent Replay in LEAN_PATH.
    supportenv={**env,'LEAN_PATH':str(d)+os.pathsep+mathpath}
    p,_=run([str(exe),'-M','3072','--root=.','-o',mod+'.olean',mod+'.lean'],d,supportenv)
    log=p.stdout;(d/(mod+'.log')).write_bytes(log)
    object_bytes=(d/(mod+'.olean')).read_bytes()
    rec=object_record(mod,source,children,object_bytes,log)
    assert rec['key']==key
    if variant=='cache':cache[key]=rec
   assert (d/(mod+'.lean')).read_bytes()==source and dig(d/(mod+'.olean'))==(cache[key]['object_sha'] if variant=='cache' else dig(d/(mod+'.olean')))
   expected=src/(mod+'.audit.txt')
   if expected.exists():assert norm(log)==norm(expected.read_bytes()),mod
   assert all(dig(d/(n+'.olean'))==v['object_sha256'] for n,v in children.items())
   stages[mod]=time.perf_counter()-start;keys[mod]={'key':key,'object_sha256':dig(d/(mod+'.olean'))}
  supporthash={f.name:dig(f) for f in d.iterdir() if f.is_file()}
  for mod in ['GroupedPort','GroupedFreshRaw']:
   start=time.perf_counter();source=(src/(mod+'.lean')).read_bytes();(d/(mod+'.lean')).write_bytes(source)
   p,_=run([str(exe),'-M','3072','--root=.']+(['-o',mod+'.olean'] if mod=='GroupedPort' else [])+[mod+'.lean'],d,localenv)
   (d/(mod+'.log')).write_bytes(p.stdout)
   assert norm(p.stdout)==norm((src/(mod+'.audit.txt')).read_bytes()),mod
   stages[mod]=time.perf_counter()-start
   assert all(dig(d/n)==h for n,h in supporthash.items())
  assert {f.name:dig(f) for f in b['path'].iterdir() if f.is_file()}==b['sha']
  if variant=='cache':guard_external()
  row={'variant':variant,'label':label,'sources':sum(1 for line in (src/'GroupedFreshRaw.audit.txt').read_text(encoding='utf8').splitlines() if 'exact zero-axiom:' in line),'cache_hits':hits,'stages':stages,'host_wall_s':time.perf_counter()-begin,'standalone_s':b['standalone_s'],'source_hashes':supporthash,'receipt_hashes':b['sha'],'port_sha256':dig(d/'GroupedPort.lean'),'fresh_sha256':dig(d/'GroupedFreshRaw.lean'),'port_log_sha256':dig(d/'GroupedPort.log'),'fresh_log_sha256':dig(d/'GroupedFreshRaw.log')}
  results.append(row);print(json.dumps(row),flush=True)
  (out/'results.json').write_text(json.dumps(results,indent=2),encoding='utf8')
# Explicit fail-closed probes, all on a private scratch location, no edits to actual inputs.
x=next(rec for rec in cache.values() if rec['deps']);mod='PellRecurrenceSupport';source=x['source'];keys=x['deps']
assert x['key']==key_for(mod,source,keys)
probes=[]
def rejects(label,fn):
 try:fn()
 except (AssertionError,FileExistsError):probes.append(label);return
 raise AssertionError('accepted '+label)
scratch=out/'negative';scratch.mkdir(exist_ok=True)
rejects('changed source bytes',lambda:install(x,mod,source+b'\n',keys,scratch))
rejects('dependent key substituted',lambda:install(x,mod,source,{k:'wrong' for k in keys},scratch))
rejects('Replay import forbidden',lambda:key_for(mod,b'import Replay\n'+source,keys))
rejects('tampered object bytes',lambda:install({**x,'object':x['object']+b'\x00'},mod,source,keys,scratch))
rejects('compiler/external key substitution',lambda:install({**x,'key':'wrong'},mod,source,keys,scratch))
(scratch/(mod+'.lean')).write_bytes(source)
rejects('existing output refused',lambda:install(x,mod,source,keys,scratch))
saved=external[0]['identity'];external[0]['identity']=[saved[0],saved[1]+1,*saved[2:]]
try:rejects('external build identity mismatch',guard_external)
finally:external[0]['identity']=saved
for label,_ in specs:
 fresh=next(r for r in results if r['label']==label and r['variant']=='fresh')
 reused=next(r for r in results if r['label']==label and r['variant']=='cache')
 assert fresh['source_hashes']==reused['source_hashes'],'Fresh vs cached stock artifact bytes differ'
start=time.perf_counter();guard_external(True);end_hash_s=time.perf_counter()-start
report={'external_setup_s':deps_s+hash_s,'external_final_hash_s':end_hash_s,'probes_rejected':probes,'results':results}
(out/'final.json').write_text(json.dumps(report,indent=2),encoding='utf8')
print(json.dumps({'final':True,'external_final_hash_s':end_hash_s,'rejected':probes}),flush=True)