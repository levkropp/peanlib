import os,subprocess,json,time,pathlib,hashlib,shutil,re
P=pathlib.Path(r'C:\Users\Med\peanlib');R=pathlib.Path(__file__).resolve().parent
mathroot=r'C:\Users\Med\landau-windows\lean\.lake\packages\mathlib'; workspace=r'C:\Users\Med\landau-windows\lean'
env={**os.environ,'LEAN_PATH':'','LEAN_SRC_PATH':'','MATHLIB_ROOT':mathroot,'MATHLIB_WORKSPACE':workspace}
def run(cmd,cwd,e):
 t=time.perf_counter();p=subprocess.run(cmd,cwd=cwd,env=e,capture_output=True,timeout=300); dt=time.perf_counter()-t
 assert p.returncode==0 and not p.stderr,(cmd,p.returncode,p.stdout[-500:],p.stderr[-500:])
 return p,dt
def txt(b):return b.decode('utf8').replace('\r\n','\n')
def loglines(output):return sorted(x for x in txt(output).splitlines() if 'exact zero-axiom:' in x)
def digest(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def bind_all(d):return {str(f.relative_to(d)):digest(f) for f in d.iterdir() if f.is_file()}
mathpath=txt(run(['node','--input-type=module','-e',"import {checkout,environment} from './survey/workspace.mjs';console.log(environment(checkout(),false).LEAN_PATH)"],P,env)[0].stdout).strip()
lean_version=txt(run(['lean','--version'],R,env)[0].stdout).strip()
assert lean_version.startswith('Lean (version 4.33.1,')
specs=[
('checked-odd-square-cohort',['OddSquareSupport'],['int_eight_dvd','int_sq_mod_four','nat_eight_dvd'],'OddSquarePort_','OddSquareFresh_','normalized'),
('checked-quadratic-pell-second-recurrence-cohort',['PellGraphHost','PellRecurrenceSupport','QuadDifference','PellSecondSupport'],['xy_succ_succ','xn_succ_succ','yn_succ_succ','xz_succ_succ','yz_succ_succ','pellZd_succ_succ'],'QuadPort_','QuadFresh_','mixed')]
results=[]
for label,support,keys,port_prefix,fresh_prefix,mode in specs:
 src=P/'survey'/label/'evidence'; base=R/'group-profile'/label/'baseline';base.mkdir(parents=True,exist_ok=True)
 for file in ['task.json','proof.json','Replay.lean','evidence.json']+[x+'.lean' for x in support]:shutil.copyfile(src/file,base/file)
 baseline_s={}
 local={**env,'LEAN_PATH':str(base)+os.pathsep+mathpath}
 for mod in ['Replay']+support:
  p,dt=run(['lean','-M','3072','--root=.','-o',mod+'.olean',mod+'.lean'],base,env if mod=='Replay' else local)
  (base/(mod+'.log')).write_bytes(p.stdout);baseline_s[mod]=dt
  if mod=='Replay':assert p.stdout.count(b'does not depend on any axioms')==6
  else:
   expected=src/(mod+'.audit.txt')
   if expected.exists():
    norm=lambda z:re.sub(r'^.*?[\\/]([^\\/\n]+\.lean:)',r'\1',txt(z).strip(),flags=re.M)
    assert norm(p.stdout)==norm(expected.read_bytes()),mod
 baseline_manifest=bind_all(base)
 baseline_cert={'compiler':lean_version,'mathlib_commit':'0df444a360eaa60ab8c11dca51a86af692955474','manifest':baseline_manifest,'baseline_s':baseline_s}
 (base.parent/'baseline-manifest.json').write_text(json.dumps(baseline_cert,indent=2),encoding='utf8')
 expected_port=[];expected_fresh=[]
 if mode=='normalized':
  for key in keys:
   expected_port+=loglines((src/(port_prefix+key+'.audit.txt')).read_bytes())
   expected_fresh+=loglines((src/(fresh_prefix+key+'.audit.txt')).read_bytes())
 else:
  expected_port=loglines((src/'GroupedPort.audit.txt').read_bytes())
  expected_fresh=loglines((src/'GroupedFreshRaw.audit.txt').read_bytes())+loglines((src/'GroupedFreshNormalized.audit.txt').read_bytes())
 for variant in (['separate','grouped'] if mode=='normalized' else ['grouped','separate']):
  variant_start=time.perf_counter();d=base.parent/variant;d.mkdir(exist_ok=True)
  # Independent exact replay and support module artifacts freshly built above;
  # validate all source and object hashes at each stage. No foreign cache.
  assert bind_all(base)==baseline_manifest
  venv={**env,'LEAN_PATH':str(d)+os.pathsep+str(base)+os.pathsep+mathpath}
  timings={}; ports=[]; fresh=[]
  def lean(mod,source,stage,save):
   path=d/(mod+'.lean');path.write_bytes(source)
   expected_source=digest(path)
   assert bind_all(base)==baseline_manifest
   p,dt=run(['lean','-M','3072','--root=.']+(['-o',mod+'.olean'] if save else [])+[mod+'.lean'],d,venv)
   assert bind_all(base)==baseline_manifest and digest(path)==expected_source
   (d/(mod+'.log')).write_bytes(p.stdout)
   timings[mod]=dt
   logs=loglines(p.stdout)
   assert logs and p.stdout.count(b'exact zero-axiom:')==len(logs)
   (ports if stage=='port' else fresh).extend(logs)
  if variant=='separate':
   for key in keys:
    mod=port_prefix+key;lean(mod,(src/(mod+'.lean')).read_bytes(),'port',True)
    mod=fresh_prefix+key;lean(mod,(src/(mod+'.lean')).read_bytes(),'fresh',False)
  elif mode=='mixed':
   for mod,stage,save in [('GroupedPort','port',True),('GroupedFreshRaw','fresh',False),('GroupedFreshNormalized','fresh',False)]:
    lean(mod,(src/(mod+'.lean')).read_bytes(),stage,save)
  else:
   # Every exact theorem and audit block comes byte-for-byte from original
   # source. Remove only import lines, prepend common imports; all three raw
   # types are propext-normalized so never mix raw-vs-normalized checks.
   def body(text):
    return ''.join(line for line in text.splitlines(keepends=True) if not line.startswith('import '))
   groupedPort='import OddSquareSupport\nimport Lean.Util.CollectAxioms\n'+''.join(body((src/(port_prefix+k+'.lean')).read_text(encoding='utf8'))+'\n' for k in keys)
   groupedFresh='import GroupedPort\nimport Lean.Util.CollectAxioms\n'+''.join(body((src/(fresh_prefix+k+'.lean')).read_text(encoding='utf8'))+'\n' for k in keys)
   lean('GroupedPort',groupedPort.encode(),'port',True)
   lean('GroupedFreshNormalized',groupedFresh.encode(),'fresh',False)
  assert sorted(ports)==sorted(expected_port) and sorted(fresh)==sorted(expected_fresh),(label,variant,ports,fresh,expected_port,expected_fresh)
  assert len(ports)==len(fresh)==len(keys)
  row={'label':label,'method':variant,'sources':len(keys),'processes':len(timings),'baseline_s':sum(baseline_s.values()),'source_exact_fresh_s':sum(timings.values()),'host_handoff_and_compile_wall_s':time.perf_counter()-variant_start,'total_including_same_baseline_s':sum(baseline_s.values())+sum(timings.values()),'stages':timings,'port_reports':ports,'fresh_reports':fresh,'baseline_manifest_sha256':digest(base.parent/'baseline-manifest.json')}
  results.append(row); print(json.dumps(row),flush=True)
  (R/'group-profile-results.json').write_text(json.dumps(results,indent=2),encoding='utf8')