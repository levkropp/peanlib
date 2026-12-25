from pathlib import Path
import hashlib,json,os,resource,subprocess,time,tempfile,sys,statistics
repo=Path(__file__).resolve().parents[2]
base=repo.parent/'peanis-stock-candidate'
inputs=repo.parent/'peanlib-fast-tools/.work'
leanbin=repo.parent/'toolchains/lean-4.33.1-linux/bin'
env={**os.environ,'PATH':str(leanbin)+os.pathsep+os.environ['PATH'],'LEAN_PATH':'','LEAN_SRC_PATH':''}
sha=lambda b:hashlib.sha256(b).hexdigest()
expected=''.join("'Replay."+n+"' does not depend on any axioms\n" for n in ('verified','paProof','paSound','paConsistent','exportedNegative','exported')).encode()
def timed(cmd,cwd,status=0):
    before=resource.getrusage(resource.RUSAGE_CHILDREN);start=time.perf_counter()
    p=subprocess.run(cmd,cwd=cwd,env=env,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
    wall=time.perf_counter()-start;after=resource.getrusage(resource.RUSAGE_CHILDREN)
    assert p.returncode==status,(cmd,p.returncode,p.stdout[:300],p.stderr[:500])
    return p,{'wall_s':wall,'cpu_s':after.ru_utime+after.ru_stime-before.ru_utime-before.ru_stime}
def cmd(root,*args):return [str(root/'.lake/build/bin/peanis'),*map(str,args)]
def valid_report(report):
    assert report['ok'] and report['kernel'] and report['verifiedBool'] and report['taskPinned']
    assert report['engine']=='certificate-stock' and report['receiptSchema']=='peanis/checked-pa/v1'
    assert report['verificationSource']=='linked-stock-v1' and report['emitCommand']=='emit-checked'
    assert report['normalizedGoal']==report['checked']['goal']
    assert report['checked']['issues']==[] and report['stdout'].encode()==expected and not report['stderr']
def standalone(src,out):
    with tempfile.TemporaryDirectory(dir=out) as d:
        path=Path(d)/'Replay.lean';path.write_bytes(src)
        p,t=timed([str(leanbin/'lean'),'Replay.lean'],path.parent)
        assert p.stdout==expected and not p.stderr and path.read_bytes()==src
    return t
def one(label,root,mode):
    d=inputs/label; proof=d/'proof.json';task=d/'task.json'
    before={x.name:sha(x.read_bytes()) for x in [proof,task]};stages={}
    if mode=='separate':
        p,stages['verify']=timed(cmd(root,'verify-checked',proof,task),root)
        report=json.loads(p.stdout)
        p,stages['emit']=timed(cmd(root,'emit-checked',proof,task),root)
        src=p.stdout;assert not p.stderr
    else:
        p,stages['verify_emit']=timed(cmd(root,'verify-emit-checked',proof,task),root)
        report=json.loads(p.stdout); src=report.pop('emittedSource').encode()
    valid_report(report)
    assert src==(d/'Replay.lean').read_bytes(),(label,mode,sha(src),sha((d/'Replay.lean').read_bytes()))
    stages['standalone']=standalone(src,repo/'.work/combined-benchmark')
    assert before=={x.name:sha(x.read_bytes()) for x in [proof,task]}
    result={'fixture':label,'mode':mode,'proof_sha256':before['proof.json'],'task_sha256':before['task.json'],'proof_bytes':proof.stat().st_size,'source_sha256':sha(src),'source_bytes':len(src),'linked_report_sha256':sha(json.dumps(report,sort_keys=True).encode()),'stages':stages}
    print(json.dumps(result),flush=True)
    return result
def negative():
    a=inputs/'quad-projection-checked';b=inputs/'signed-magnitude-checked'
    p,_=timed(cmd(repo,'verify-emit-checked',a/'proof.json'),repo,status=1); r=json.loads(p.stdout);assert r['error']=='task_required' and 'emittedSource' not in r
    p,_=timed(cmd(repo,'verify-emit-checked',a/'proof.json',b/'task.json'),repo,status=1);r=json.loads(p.stdout);assert r['error']=='task_mismatch' and 'emittedSource' not in r
    p,_=timed(cmd(repo,'verify-emit-checked',a/'task.json',a/'task.json'),repo,status=1);r=json.loads(p.stdout);assert not r['ok'] and 'emittedSource' not in r
    print('negative inputs fail closed: missing task, mismatched task, incomplete proof',flush=True)
if __name__=='__main__':
    negative()
    pairs=[]
    labels=sys.argv[1:] or ['quad-projection-checked','quad-scalar-checked','odd-square-checked']
    for idx,label in enumerate(labels):
        for mode in (['separate','combined'] if idx%2==0 else ['combined','separate']):
            pairs.append(one(label,base if mode=='separate' else repo,mode))
        assert pairs[-1]['linked_report_sha256']==pairs[-2]['linked_report_sha256']
        assert pairs[-1]['source_sha256']==pairs[-2]['source_sha256']
    (repo/'.work/combined-benchmark/results.json').write_text(json.dumps(pairs,indent=2)+'\n')
