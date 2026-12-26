from pathlib import Path
import os,subprocess,time,json
R=Path(__file__).resolve().parent;T=R.parent
P=Path.home()/'peanlib'
lean=Path.home()/'.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean.exe'
env={**os.environ,'LEAN_PATH':str(R)+os.pathsep+str(T/'peanis-v003-profile-isolated/.lake/build/lib/lean'),'LEAN_SRC_PATH':''}
specs={'MediumDAG':'checked-odd-square-cohort','LargeDAG':'checked-quadratic-pell-second-recurrence-cohort'}
for tag,label in specs.items():
 d=R/tag;d.mkdir(exist_ok=True);src=P/'survey'/label/'evidence'
 t=time.perf_counter()
 try:
  p=subprocess.run([str(lean),'-M','2048','--run','GenerateDAGPlan.lean',str(src/'proof.json'),str(src/'task.json'),str(d)],cwd=R,env=env,capture_output=True,timeout=90)
  log=p.stdout+p.stderr;(d/'generator.log').write_bytes(log)
  result={'tag':tag,'wall_s':time.perf_counter()-t,'returncode':p.returncode,'log':log.decode(errors='replace')}
 except subprocess.TimeoutExpired as x:
  (d/'generator.log').write_bytes((x.stdout or b'')+(x.stderr or b''))
  result={'tag':tag,'wall_s':time.perf_counter()-t,'returncode':None,'timeout':True}
 (d/'generation.json').write_text(json.dumps(result,indent=2),encoding='utf8'); print(json.dumps(result,ensure_ascii=True),flush=True)
