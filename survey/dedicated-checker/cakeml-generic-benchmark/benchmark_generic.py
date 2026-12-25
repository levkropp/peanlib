from pathlib import Path
import subprocess,time,statistics,hashlib,json,os,platform,re,resource
root=Path(__file__).parent.resolve()
raw=(root/'../m14-slean-bench/source/candidate.stream').read_bytes()
auth=(root/'generic-authority.stream').read_bytes()
small=b'M12-CONSTRUCTOR-1 9\nC 1\nC 6\nA 1 0\nA 2 0\nC 11\nA 4 0\nC 20\nA 6 5\nC 18\nT 3\nP 7\n'
auth2=(root/'generic-small-authority.stream').read_bytes()
exe={'cake':root/'cake-x64/generic-wrapper.cake','lean':root/'lean-lite/lean-checker-generic'}
head=b'ACCEPT-PA-AUTH-1\n'; tail=b'END-PA-ACCEPT-1\n'; reject=b'REJECT-PA-1\n'
sha=lambda b:hashlib.sha256(b).hexdigest()
def run(mode,data,accept,stage=False):
    before=resource.getrusage(resource.RUSAGE_CHILDREN)
    now=time.perf_counter_ns()
    p=subprocess.run([exe[mode]]+(['--timings'] if stage else []),input=data,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
    wall=(time.perf_counter_ns()-now)/1e6
    after=resource.getrusage(resource.RUSAGE_CHILDREN)
    cpu=(after.ru_utime+after.ru_stime-before.ru_utime-before.ru_stime)*1000
    assert p.returncode==0 and p.stdout==(head+data+tail if accept else reject),(mode,p.returncode,p.stdout[:100],p.stderr)
    assert not p.stderr or stage,(mode,p.stderr)
    return {'mode':mode,'ms':wall,'cpu_ms':cpu,'stages':{k:int(v)/1e6 for k,v in re.findall(r'(\w+)_ns=(\d+)',p.stderr.decode())} if stage else {}}
tests=[
 ('carry',auth+raw,True),('small independent authority',auth2+small,True),
 ('valid wrong theorem',auth+small,False),('wrong authority',auth2+raw,False),
 ('bad auth target root',auth.replace(b'T 167\n',b'T 0\n')+raw,False),
 ('auth proof tag',auth.replace(b'C 1\n',b'C 19\n',1)+raw,False),
 ('auth non-prior ID',auth.replace(b'A 1 0\n',b'A 168 0\n',1)+raw,False),
 ('auth leading zero',auth.replace(b'M12-TARGET-1 168',b'M12-TARGET-1 0168')+raw,False),
 ('auth extra LF',auth+b'\n'+raw,False),('auth no LF',auth[:-1]+raw,False),
 ('wrong cert root',auth+raw.replace(b'P 9955\n',b'P 0\n'),False),
 ('proof extra LF',auth+raw+b'\n',False),('proof no LF',auth+raw[:-1],False),
 ('non-UTF8',b'\xff'+auth+raw,False)]
checks=[]
for label,data,accept in tests:
    for mode in exe:run(mode,data,accept)
    checks.append({'case':label,'sha256':sha(data),'accept':accept})
def stats(values):
    return {'median':statistics.median(values),'mean':statistics.mean(values),'min':min(values),'max':max(values),'p90':sorted(values)[int((len(values)-1)*.9)],'n':len(values)}
batches={}
for label,data,ok in [('carry',auth+raw,True),('small',auth2+small,True),('empty-input',b'',False)]:
    for mode in exe:run(mode,data,ok)
    runs=[]
    # Balanced fresh subprocess ordering, both input via same pipe, exact full output.
    for k in range(12):
        for mode in ('cake','lean','lean','cake') if k%2==0 else ('lean','cake','cake','lean'):
            runs.append(run(mode,data,ok))
    stages=[run('lean',data,ok,True) for k in range(12)]
    summary={mode:stats([i['ms'] for i in runs if i['mode']==mode]) for mode in exe}
    summary['cpu_ms']={mode:stats([i['cpu_ms'] for i in runs if i['mode']==mode]) for mode in exe}
    summary['lean_cpu_over_cake']=summary['cpu_ms']['lean']['median']/summary['cpu_ms']['cake']['median']
    summary['lean_over_cake']=summary['lean']['median']/summary['cake']['median']
    summary['lean_stage_ms']={k:stats([i['stages'][k] for i in stages]) for k in stages[0]['stages']}
    batches[label]={'input_sha256':sha(data),'bytes':len(data),'output_sha256':sha(head+data+tail if ok else reject),'runs':runs,'stage_runs':stages,'summary':summary}
report={'host':platform.platform(),'cpu_count':os.cpu_count(),'exe_sha256':{k:sha(p.read_bytes()) for k,p in exe.items()},'cases':checks,'batches':batches,'notes':'Exact same wire protocol and expected output. Lean optimized array decoder vs CakeML verified persistent sptree; stock native Lean timings annotated separate from untimed exact fresh subprocess runs. CakeML source AST unchanged; cannot separate parse/verify internally without a distinct instrumented AST; tiny/empty inputs approximate launch/IO floor. Official I/O proof build ran concurrently, alternated fresh processes.'}
(root/'benchmark-generic-cpu.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:v['summary'] for k,v in batches.items()},indent=2))
