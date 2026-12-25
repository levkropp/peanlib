import subprocess,os,hashlib,json,re
from pathlib import Path
root=Path(r'C:\Users\Med\AppData\Local\Temp\peanis-stock-replay-core-m11')
rules=Path(r'C:\Users\Med\AppData\Local\Temp\slean-peanis-refinement-m10-iota')
exe=Path(r'C:\Users\Med\AppData\Local\Temp\stock-lean4export-v433\.lake\build\bin\lean4export.exe')
env=os.environ.copy();env['LEAN_PATH']=str(root/'rules-own')+os.pathsep+str(root)
env['PATH']=str(Path(r'C:\Users\Med\.elan\toolchains\leanprover--lean4---v4.33.1\bin'))+os.pathsep+env['PATH']
for mod,ns,sha,count in [('RulesStock','StockRules','80242756d66bc40ebe2e626855f4fb4487c7168d74385c6c8717f654a4d2e3ce',20),('PeanisRules','CheckerRules','f312a24199b5223e9c8fccd4d626b12ff9a44e23f536518ee8775673dd76b8a6',24)]:
 source=(rules/(mod+'.lean')).read_bytes()
 assert hashlib.sha256(source).hexdigest()==sha
 targets=[ns+'.'+x for x in re.findall(r'^theorem\s+([A-Za-z][A-Za-z0-9_]*)',source.decode(),re.M)]
 assert len(targets)==count
 p=subprocess.run([str(exe),mod,'--',*targets],cwd=root,env=env,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
 print(mod,'exit',p.returncode,'bytes',len(p.stdout),'sha256',hashlib.sha256(p.stdout).hexdigest(),'stderr',p.stderr.decode(errors='replace'))
 assert p.returncode==0
 assert p.stdout==(root/(mod+'.ndjson')).read_bytes(), 'independent own stock rebuild differs'; print('independent own stock rebuild exact byte identity')
 names={0:()};decls=[]
 for line in p.stdout.decode().splitlines():
  r=json.loads(line)
  if 'in' in r:
   k=next(k for k in r if k!='in');q=r[k];names[r['in']]=names[q['pre']]+((k,q.get('str',q.get('i'))),)
  elif not any(x in r for x in ('meta','ie','il')):
   k=next(iter(r));q=r[k];entries=[q] if k!='inductive' else [x for g in ('types','ctors','recs') for x in q[g]]
   decls.extend((k,names[v['name']]) for v in entries)
 print(mod,'declarations',len(decls),'targets',len(targets),'candidate-local',sum(n and n[0]==('str','Replay') for k,n in decls),'forbidden',[k for k,n in decls if k in ('axiom','opaque','quot')])
 assert all(any(n==tuple(('str',s) for s in x.split('.')) for k,n in decls) for x in targets)
 assert not any(n and n[0]==('str','Replay') for k,n in decls)
 assert not any(k in ('axiom','opaque','quot') for k,n in decls)

