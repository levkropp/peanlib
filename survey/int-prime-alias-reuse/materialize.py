from pathlib import Path
import json,subprocess,hashlib,re,os
root=Path(__file__).resolve().parents[2];out=Path(__file__).resolve().parent;target=['IntPrimeSupport','IntPrimePort_prime_iff_natAbs_prime','IntPrimePort_isCoprime_iff_nat_coprime'];allfiles=subprocess.check_output(['git','ls-files','survey/*.lean','survey/**/*.lean'],cwd=root,text=True).splitlines();by={}
for f in allfiles:by.setdefault(Path(f).stem,[]).append(f)
seen={};order=[]
def find(name):
 if name not in by:raise KeyError(name)
 paths=by[name]
 if len(paths)>1:
  vals=[subprocess.check_output(['git','show','HEAD:'+p],cwd=root) for p in paths]
  if len(set(vals))!=1:raise Exception(('conflicting module',name,paths))
 return paths[0]
def add(name):
 if name in seen:return
 path=find(name);data=subprocess.check_output(['git','show','HEAD:'+path],cwd=root);text=data.decode();seen[name]={'path':path,'sha256':hashlib.sha256(data).hexdigest()};(out/(name+'.lean')).write_bytes(data)
 for imp in re.findall(r'^import\s+([^\s]+)',text,re.M):
  if imp.split('.')[0] in ['Mathlib','Init','Lean','Std','Peanis','PeanisMeta','Batteries','Qq']:continue
  add(imp)
 order.append(name)
for n in target:add(n)
(out/'compile-plan.json').write_text(json.dumps({'order':order,'paths':seen},indent=2)+'\n');print('host modules',len(order),order)
