import json,pathlib,subprocess,time,concurrent.futures as cf
p=json.loads(pathlib.Path('pell-generator-dag-plan.json').read_text())
mods=set()
for k,v in p.items():
 mods.add(v['module'])
 if v['formal']:mods.add(v['formal'])
 if k in ['traceextend','gbase','actable']:mods.add('LegacyBlockSupport')
deps={m:{line.split()[1] for line in pathlib.Path(m+'.lean').read_text().splitlines() if line.startswith('import ') and line.split()[1] in mods} for m in mods}
done={m for m in mods if pathlib.Path(m+'.olean').is_file() and pathlib.Path(m+'.audit.txt').is_file() and 'does not depend on any axioms' in pathlib.Path(m+'.audit.txt').read_text()}
waiting=mods-done
def run(m):
 t=time.time()
 with open(m+'.audit.txt','w') as f:
  r=subprocess.run(['lean','--root=.','-o',m+'.olean',m+'.lean'],stdout=f,stderr=subprocess.STDOUT)
 if r.returncode:raise RuntimeError(m+' '+pathlib.Path(m+'.audit.txt').read_text()[-5000:])
 log=pathlib.Path(m+'.audit.txt').read_text()
 assert 'depends on axioms:' not in log and 'does not depend on any axioms' in log,m
 return m,round(time.time()-t,3)
print(len(mods),'modules',len(done),'already stock',flush=True)
with cf.ThreadPoolExecutor(max_workers=4) as pool:
 futures={}
 while waiting or futures:
  for m in sorted(waiting):
   if len(futures)>=4:break
   if deps[m]<=done:futures[pool.submit(run,m)]=m;waiting.remove(m)
  if not futures:raise RuntimeError('stalled '+repr({k:deps[k]-done for k in waiting}))
  for f in cf.wait(futures,return_when=cf.FIRST_COMPLETED)[0]:
   m,elapsed=f.result();del futures[f];done.add(m)
   print(m,elapsed,len(done),'/',len(mods),flush=True)
