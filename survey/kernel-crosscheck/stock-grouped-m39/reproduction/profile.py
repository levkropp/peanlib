import os,subprocess,json,time,pathlib,hashlib,statistics
P=pathlib.Path(r'C:\Users\Med\peanlib')
R=pathlib.Path(__file__).resolve().parent
exe=R/'.lake/build/bin/peanis.exe'
env={**os.environ,'LEAN_PATH':'','LEAN_SRC_PATH':''}
labels=['checked-quadratic-pell-polynomial-cohort','checked-odd-square-cohort','checked-quadratic-pell-second-recurrence-cohort']
sha=lambda b:hashlib.sha256(b).hexdigest()
expected="".join("'Replay."+x+"' does not depend on any axioms\n" for x in ['verified','paProof','paSound','paConsistent','exportedNegative','exported'])
def run(cmd,cwd):
 t=time.perf_counter(); p=subprocess.run(cmd,cwd=cwd,env=env,capture_output=True,timeout=240); dt=time.perf_counter()-t
 if p.returncode: raise Exception((cmd,p.returncode,p.stdout[-300:],p.stderr[-300:]))
 return p,dt
results=[]
for repeat in range(3):
 for label in labels if repeat%2==0 else list(reversed(labels)):
  src=P/'survey'/label/'evidence'; d=R/'profile'/label/f'round-{repeat}';d.mkdir(parents=True,exist_ok=True)
  proof,task=(src/x for x in ['proof.json','task.json'])
  final,dt=run([str(exe),'verify-emit-checked',str(proof),str(task)],R)
  report=json.loads(final.stdout)
  replay=report.pop('emittedSource').encode()
  assert replay==(src/'Replay.lean').read_bytes(),(sha(replay),sha((src/'Replay.lean').read_bytes()))
  assert report['ok'] and report['kernel'] and report['verifiedBool'] and report['taskPinned'] and report['checked']['issues']==[] and report['stdout'].replace('\r\n','\n')==expected and not report['stderr']
  (d/'Replay.lean').write_bytes(replay)
  (d/'producer.json').write_text(json.dumps(report,separators=(',',':')),encoding='utf8')
  p,st=run(['lean','-M','3072','--root=.','-o','Replay.olean','Replay.lean'],d)
  assert p.stdout.decode().replace('\r\n','\n')==expected and not p.stderr,(p.stdout[:300],p.stderr[:300])
  (d/'standalone.log').write_bytes(p.stdout)
  row={'label':label,'round':repeat,'proof_bytes':proof.stat().st_size,'proof_sha256':sha(proof.read_bytes()),'task_sha256':sha(task.read_bytes()),'source_sha256':sha(replay),'producer_s':dt,'standalone_s':st,'sum_s':dt+st}
  results.append(row);print(json.dumps(row),flush=True)
  (R/'profile-results.json').write_text(json.dumps(results,indent=2),encoding='utf8')