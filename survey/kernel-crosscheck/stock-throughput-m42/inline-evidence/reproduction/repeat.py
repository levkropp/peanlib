import os,json,subprocess,time,pathlib,hashlib,shutil,statistics
P=pathlib.Path.home()/'peanlib';R=pathlib.Path(__file__).resolve().parent
env={**os.environ,'MATHLIB_ROOT':str(pathlib.Path.home()/'landau-windows/lean/.lake/packages/mathlib'),'MATHLIB_WORKSPACE':str(pathlib.Path.home()/'landau-windows/lean'),'LEAN_PATH':'','LEAN_SRC_PATH':'','ELAN_TOOLCHAIN':'leanprover/lean4:v4.33.1'}
lean=pathlib.Path.home()/'.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean.exe'
def run(cmd,cwd,e):
 t=time.perf_counter();p=subprocess.run([str(a) for a in cmd],cwd=cwd,env=e,capture_output=True,timeout=180);dt=time.perf_counter()-t
 assert p.returncode==0 and not p.stderr,(cmd,p.returncode,p.stdout[-800:],p.stderr[-500:])
 return p,dt
def dig(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def norm(b):return b.decode('utf8').replace('\r\n','\n')
mathpath=norm(run(['node','--input-type=module','-e',"import {checkout,environment} from './survey/workspace.mjs';console.log(environment(checkout(),false).LEAN_PATH)"],P,env)[0].stdout).strip()
first=json.loads((R/'results.json').read_text()); results=[{**x,'round':1} for x in first]
for round in [2,3]:
 for ix,c in enumerate(['list-vector-indexes','list-rotate-slow']):
  base=R/c/'baseline'; pinned=json.loads((base.parent/'baseline-manifest.json').read_text())
  variants=['legacy','inline'] if (round+ix)%2==1 else ['inline','legacy']
  for var in variants:
   pred=next(x for x in first if x['cohort']==c and x['variant']==var)
   src=base.parent/var; d=base.parent/f'round-{round}-{var}';d.mkdir(exist_ok=False)
   began=time.perf_counter()
   assert {f.name:dig(f) for f in base.iterdir() if f.is_file()}==pinned
   host={**env,'LEAN_PATH':str(d)+os.pathsep+str(base)+os.pathsep+mathpath}
   stages={}
   def execute(mod,save=False):
    shutil.copyfile(src/(mod+'.lean'),d/(mod+'.lean'))
    p,dt=run([lean,'-M','3072','--root=.']+(['-o',mod+'.olean'] if save else [])+[mod+'.lean'],d,host)
    (d/(mod+'.log')).write_bytes(p.stdout)
    assert norm(p.stdout)==norm((src/(mod+'.log')).read_bytes()),(c,var,mod)
    assert dig(d/(mod+'.lean'))==dig(src/(mod+'.lean'))
    return dt
   stages['port_s']=execute('GroupedPort',True)
   obj=dig(d/'GroupedPort.olean');assert obj==pred['port_object_sha256'],'Freshly stock-built port object bytes changed'
   stages['probe_s']=execute('TypeProbe') if var=='legacy' else 0
   for mod in ['GroupedFreshRaw','GroupedFreshNormalized']:
    if (src/(mod+'.lean')).exists():stages[mod+'_s']=execute(mod)
    assert dig(d/'GroupedPort.olean')==obj
   assert {f.name:dig(f) for f in base.iterdir() if f.is_file()}==pinned
   row={**pred,'round':round,'host_wall_s':time.perf_counter()-began,'host_process_sum_s':sum(stages.values()),'total_including_common_s':pred['common_stock_replay_s']+sum(stages.values()),'stages':stages}
   results.append(row);print(json.dumps(row),flush=True)
   (R/'repeat-results.json').write_text(json.dumps(results,indent=2),encoding='utf8')
med={c:{v:{'host_wall_s':statistics.median(x['host_wall_s'] for x in results if x['cohort']==c and x['variant']==v),'classification_s':statistics.median(x['stages']['port_s']+x['stages']['probe_s'] for x in results if x['cohort']==c and x['variant']==v),'total_including_common_s':statistics.median(x['total_including_common_s'] for x in results if x['cohort']==c and x['variant']==v)} for v in ['legacy','inline']} for c in ['list-vector-indexes','list-rotate-slow']}
(R/'medians.json').write_text(json.dumps(med,indent=2),encoding='utf8')
print(json.dumps(med),flush=True)
