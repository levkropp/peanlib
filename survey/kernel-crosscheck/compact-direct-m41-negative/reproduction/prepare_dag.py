from pathlib import Path
import os,subprocess,hashlib,json,re,sys,time
R=Path(__file__).resolve().parent;T=R.parent
P=Path.home()/'peanlib'; V=T/'peanis-v003-profile-isolated'
lean=Path.home()/'.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean.exe'
env={**os.environ,'LEAN_PATH':str(R)+os.pathsep+str(V/'.lake/build/lib/lean'),'LEAN_SRC_PATH':''}
standenv={**env,'LEAN_PATH':''}
specs={'MediumDAG':'checked-odd-square-cohort','LargeDAG':'checked-quadratic-pell-second-recurrence-cohort'}
def sha(b):return hashlib.sha256(b).hexdigest()
def prepare(tag,d):
 label=specs[tag]; src=P/'survey'/label/'evidence'
 ev=json.loads((src/'evidence.json').read_text(encoding='utf8'))
 assert ev['theory']=='pa'
 for key,f in [('task','task.json'),('proof','proof.json'),('replay','Replay.lean')]:assert sha((src/f).read_bytes())==ev['sha256'][key]
 standalone=(d/'OriginalStandalone.lean').read_bytes()
 assert standalone==(src/'Replay.lean').read_bytes(),(tag,sha(standalone),sha((src/'Replay.lean').read_bytes()))
 linked=(d/'OriginalLinked.lean').read_bytes()
 bodyMarker=b'\n\nnamespace Replay\n'
 bodyS=standalone[standalone.index(bodyMarker):];bodyL=linked[linked.index(bodyMarker):]
 assert bodyS==bodyL,'original linked/standalone checked proof body differs'
 marker=b'run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified\n'
 assert bodyS.count(marker)==1
 patch=(b'set_option maxRecDepth 32768 in\n'
        b'set_option maxHeartbeats 32000000 in\n'
        b'theorem compactCertificateExact : CompactPA.verified target CompactHints.rows CompactHints.root = some certificate := by rfl\n'
        b'theorem verified : Peanis.accept .pa target certificate = true := CompactPA.verify_sound compactCertificateExact\n')
 body=bodyS.replace(marker,patch)
 hints=(d/'Hints.lean.txt').read_bytes()
 core=(R/'CompactPA.lean').read_text(encoding='utf8')
 assert core.startswith('import Peanis\n')
 core='\n'.join(x for x in core.splitlines()[1:] if not x.startswith('#print axioms ')).encode()+b'\n'
 prefix=standalone[:standalone.index(b'namespace PeanisMeta.Direct')]
 table=(R/'CompactPlanTable.lean').read_text(encoding='utf8')
 table='\n'.join(x for x in table.splitlines() if not x.startswith('import ')).encode()+b'\n'
 compactS=prefix+core+b'\n'+table+b'\n'+hints+body
 compactL=b'import Peanis.Export\nimport CompactPA\nimport CompactPlanTable\n\n'+hints+body
 for n,b in [('CompactStandalone.lean',compactS),('CompactLinked.lean',compactL)]:
  (d/n).write_bytes(b)
  assert b.count(b'theorem compactCertificateExact :')==1
  assert b.count(b'run_cmd PeanisMeta.Checked.install')==0
 # Original target/certificate and semantic outputs literally unchanged.
 before,after=bodyS.split(marker)
 assert body==before+patch+after
 meta={'label':label,'proof_bytes':(src/'proof.json').stat().st_size,
 'task_sha':ev['sha256']['task'],'proof_sha':ev['sha256']['proof'],
 'original_source_sha':sha(standalone),'original_source_bytes':len(standalone),
 'compact_linked_sha':sha(compactL),'compact_linked_bytes':len(compactL),
 'compact_standalone_sha':sha(compactS),'compact_standalone_bytes':len(compactS),
 'hints_sha':sha(hints),'hints_bytes':len(hints)}
 (d/'Binding.json').write_text(json.dumps(meta,indent=2),encoding='utf8')
 return meta
def run(label,cmd,d,e,timeout=60):
 start=time.perf_counter()
 try:
  p=subprocess.run(cmd,cwd=d,env=e,capture_output=True,timeout=timeout)
  (d/(label+'.log')).write_bytes(p.stdout+p.stderr)
  return {'label':label,'wall_s':time.perf_counter()-start,'rc':p.returncode,'log_tail':(p.stdout+p.stderr)[-350:].decode(errors='replace')}
 except subprocess.TimeoutExpired as x:
  (d/(label+'.log')).write_bytes((x.stdout or b'')+(x.stderr or b''))
  return {'label':label,'wall_s':time.perf_counter()-start,'rc':None,'timeout':True}
def test(tag):
 d=R/tag
 m=prepare(tag,d)
 print(json.dumps(m),flush=True)
 l=run('compact_linked',[str(lean),'-M','3072','CompactLinked.lean'],d,env,120)
 print(json.dumps(l,ensure_ascii=True),flush=True)
 results=[l]
 if l['rc']==0:
  expected=json.loads((P/'survey'/specs[tag]/'evidence/evidence.json').read_text(encoding='utf8'))['standalone'].replace('\r\n','\n')
  assert (d/'compact_linked.log').read_text(encoding='utf8').replace('\r\n','\n')==expected
  s=run('compact_standalone',[str(lean),'-M','3072','CompactStandalone.lean'],d,standenv,120)
  results.append(s);print(json.dumps(s,ensure_ascii=True),flush=True)
  if s['rc']==0:assert (d/'compact_standalone.log').read_text(encoding='utf8').replace('\r\n','\n')==expected
 (d/'test-results.json').write_text(json.dumps(results,indent=2),encoding='utf8')
 return all(x['rc']==0 for x in results)
if __name__=='__main__':
 tag=sys.argv[1]
 test(tag)
