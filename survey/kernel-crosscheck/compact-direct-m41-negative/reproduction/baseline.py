from pathlib import Path
import subprocess,os,json,time,hashlib
R=Path(__file__).resolve().parent;T=R.parent;P=Path.home()/'peanlib';V=T/'peanis-v003-profile-isolated'
exe=V/'.lake/build/bin/peanis.exe';lean=Path.home()/'.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean.exe'
env={**os.environ,'LEAN_PATH':'','LEAN_SRC_PATH':'','PATH':str(lean.parent)+os.pathsep+os.environ['PATH']}
specs={'Medium':'checked-odd-square-cohort','Large':'checked-quadratic-pell-second-recurrence-cohort'}
def sha(b):return hashlib.sha256(b).hexdigest()
def run(cmd,d):
 t=time.perf_counter();p=subprocess.run(cmd,cwd=d,env=env,capture_output=True,timeout=120)
 assert p.returncode==0,(cmd,p.stdout[-400:],p.stderr[-300:])
 return p,time.perf_counter()-t
results=[]
for tag,label in specs.items():
 d=R/(tag+'StockBaseline');d.mkdir(exist_ok=True);src=P/'survey'/label/'evidence'
 ev=json.loads((src/'evidence.json').read_text(encoding='utf8'))
 proof=src/'proof.json';task=src/'task.json'
 assert sha(proof.read_bytes())==ev['sha256']['proof'] and sha(task.read_bytes())==ev['sha256']['task']
 r,producer=run([str(exe),'verify-emit-checked',str(proof),str(task)],V)
 report=json.loads(r.stdout);standalone=report.pop('emittedSource').encode()
 assert standalone==(src/'Replay.lean').read_bytes()
 assert report['ok'] and report['kernel'] and report['taskPinned'] and report['verifiedBool'] and report['checked']['issues']==[]
 (d/'Replay.lean').write_bytes(standalone);(d/'producer.json').write_text(json.dumps(report),encoding='utf8')
 p,replay=run([str(lean),'-M','3072','Replay.lean'],d)
 assert p.stdout.decode().replace('\r\n','\n')==ev['standalone'].replace('\r\n','\n') and not p.stderr
 (d/'standalone.log').write_bytes(p.stdout)
 row={'tag':tag,'proof_bytes':proof.stat().st_size,'proof_sha256':sha(proof.read_bytes()),'task_sha256':sha(task.read_bytes()),'source_sha256':sha(standalone),'producer_s':producer,'standalone_s':replay,'total_s':producer+replay}
 results.append(row);print(json.dumps(row),flush=True)
 (R/'actual-stock-baseline.json').write_text(json.dumps(results,indent=2),encoding='utf8')
