from pathlib import Path
import subprocess,time,statistics,json,tempfile,hashlib
root=Path(__file__).parent.resolve()
fixture=(root/'../m14-slean-bench/source/candidate.stream').resolve()
data=fixture.read_bytes()
def run(which,path):
    t=time.perf_counter_ns()
    if which=='cake':
        with path.open('rb') as stdin:
            p=subprocess.run([root/'cake-x64/checker.cake'],stdin=stdin,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
    else:
        p=subprocess.run([root/'lean-native/lean-checker',path],stdout=subprocess.PIPE,stderr=subprocess.PIPE)
    return {'ms':(time.perf_counter_ns()-t)/1e6,'returncode':p.returncode,'stdout':p.stdout.decode(),'stderr':p.stderr.decode()}
# ABBA, repeated, separate fresh processes.
rows=[]
for k in range(8):
    for mode in ('cake','lean','lean','cake'):
        result=run(mode,fixture);assert result['returncode']==0 and result['stdout']=='ACCEPT\n', result
        rows.append({'mode':mode,**result})
cases={'valid':data,'missing-final-LF':data[:-1], 'extra-LF':data+b'\n','bad-target':data.replace(b'T 167\n',b'T 0\n'),'bad-proof-root':data.replace(b'P 9955\n',b'P 0\n'),'forward-ID':data.replace(b'A 1 0\n',b'A 2 0\n',1),'noncanonical-decimal':data.replace(b'9956\n',b'09956\n',1),'bad-header':data.replace(b'M12-',b'M13-',1)}
# Exact valid closed small equality 0=0, certificate law refl. Same wire syntax.
small=b'M12-CONSTRUCTOR-1 9\nC 1\nC 6\nA 1 0\nA 2 0\nC 11\nA 4 0\nC 20\nA 6 5\nC 18\nT 3\nP 7\n'
cases.update({'refl-zero':small,'hole':small.replace(b'P 7\n',b'P 8\n'), 'wrong-sort':small.replace(b'A 6 5\n',b'A 6 0\n')})
checks={}
with tempfile.TemporaryDirectory() as directory:
    for key,blob in cases.items():
        path=Path(directory)/'in';path.write_bytes(blob)
        entries=[run(mode,path) for mode in ('cake','lean')]
        expected='ACCEPT\n' if key in ('valid','refl-zero') else 'REJECT\n'
        for result in entries:assert result['returncode']==0 and result['stdout']==expected,(key,result)
        checks[key]=expected.strip()
medians={x:statistics.median(r['ms'] for r in rows if r['mode']==x) for x in ('cake','lean')}
report={'fixture_sha256':hashlib.sha256(data).hexdigest(),'rows':rows,'checks':checks,'median_ms':medians}
(root/'benchmark.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items() if k!='rows'},indent=2))
