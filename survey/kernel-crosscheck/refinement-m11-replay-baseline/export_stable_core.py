import subprocess,os,hashlib,json
from pathlib import Path
root=Path(r'C:\Users\Med\AppData\Local\Temp\peanis-stock-replay-core-m11')
exe=Path(r'C:\Users\Med\AppData\Local\Temp\stock-lean4export-v433\.lake\build\bin\lean4export.exe')
env=os.environ.copy();env['LEAN_PATH']=str(root)
env['PATH']=str(Path(r'C:\Users\Med\.elan\toolchains\leanprover--lean4---v4.33.1\bin'))+os.pathsep+env['PATH']
targets=['Peanis.ReplayBlock.link','Peanis.ReplayBlock.finish','Peanis.export_negative','Peanis.export_correct','Peanis.consistent','Peanis.accept_iff','Peanis.rejectsFalse']
p=subprocess.run([str(exe),'Replay','--',*targets],cwd=root,env=env,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
print('exit',p.returncode,'bytes',len(p.stdout),'sha256',hashlib.sha256(p.stdout).hexdigest(),'stderr',p.stderr.decode(errors='replace'))
assert p.returncode==0
assert p.stdout==(root/'StableCore.ndjson').read_bytes(), 'exact fixed stable export differs'
names={0:()};decls=[]
for line in p.stdout.decode().splitlines():
 r=json.loads(line)
 if 'in' in r:
  k=next(k for k in r if k!='in');q=r[k];names[r['in']]=names[q['pre']]+((k,q.get('str',q.get('i'))),)
 elif not any(x in r for x in ('meta','ie','il')):
  k=next(iter(r));q=r[k];entries=[q] if k!='inductive' else [x for g in ('types','ctors','recs') for x in q[g]]
  decls.extend((k,names[v['name']]) for v in entries)
print('names',len(decls),'targets',[(x,any(n==tuple(('str',s) for s in x.split('.')) for k,n in decls)) for x in targets])
print('candidate namespace',sum(n and n[0]==('str','Replay') for k,n in decls),'forbidden kinds',[k for k,n in decls if k in ('axiom','quot','opaque')])
assert all(any(n==tuple(('str',s) for s in x.split('.')) for k,n in decls) for x in targets)
assert not any(n and n[0]==('str','Replay') for k,n in decls)
assert not any(k in ('axiom','quot','opaque') for k,n in decls)

