from pathlib import Path
from collections import defaultdict,Counter
import sys
p=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('fresh.trace')
fs={}; stack=[]; memo={}; type_cache={}; vals={}; spines={}; roots=[]; rootout=None; ct=Counter(); names={}; levels={}; universe_lists={}
for line in p.open():
 q=line.split(); k=q[0]
 if k=='B':
  i,parent,mode,l,r,ctx=q[1:];assert i not in fs and parent==(stack[-1] if stack else '0')
  f=fs[i]={'mode':mode,'l':l,'r':r,'ctx':ctx,'ch':[],'marks':[],'p':None,'m':[],'h':[]}
  if stack:fs[parent]['ch'].append(i)
  else:roots.append(i)
  stack.append(i)
 elif k=='K':
  i,rule,l,r=q[1:];assert stack[-1]==i
  f=fs[i];f['marks'].append((rule,l,r))
  if rule=='type-insert':type_cache[l]=r
  if rule=='type-cache':assert type_cache[l]==r
 elif k in ('H','M'):
  i,l,r=q[1:];assert stack[-1]==i;pair=tuple(sorted((l,r)))
  if k=='M':
   assert any(fs[c]['mode']=='C' and fs[c]['l']==l and fs[c]['r']==r and fs[c]['res']=='1' for c in fs[i]['ch'])
   memo[pair]=i;fs[i]['m'].append(pair)
  else:
   assert pair in memo and fs[memo[pair]]['res']=='1';fs[i]['h'].append(pair)
 elif k=='P':
  i,a,t,d=q[1:];assert stack[-1]==i and fs[i]['p'] is None;fs[i]['p']=(a,t,d)
 elif k=='D':
  i,mode,result=q[1:];assert stack.pop()==i
  f=fs[i];assert mode==f['mode'];f['res']=result
  l,r=f['l'],f['r'];cs=[fs[c] for c in f['ch']]
  if mode=='T' and result!='-':
   assert any(x[0] in ('type-node','type-cache') and x[1]==l and x[2]==result for x in f['marks'])
  if mode=='A' and result=='1':
   a,at,d=f['p'];assert (a,d)==(l,r)
   assert len(cs)==(1 if at==d else 2)
   assert cs[0]['mode']=='T' and cs[0]['l']==a and cs[0]['res']==at
   if at!=d:assert cs[1]['mode']=='E' and cs[1]['l']==at and cs[1]['r']==d and cs[1]['res']=='1'
  if mode=='E' and result=='1':
   if f['marks'] and f['marks'][-1][0]=='id':assert l==r and not cs
   elif f['h']:assert tuple(sorted((l,r))) in f['h'] and not cs
   elif f['m']:assert tuple(sorted((l,r))) in f['m'] and len(cs)==1 and cs[0]['mode']=='C' and cs[0]['res']=='1'
   else:raise AssertionError((i,f))
  if mode=='C' and result=='1':
   assert f['marks'];rule=f['marks'][-1][0];assert rule in ['quick','bool-true','quick-reduced','proof-irrel','lazy','constant','local','proj','reduce','app','eta','eta-struct','unit-like']
  if result!='-' and (mode=='T' or result=='1'):ct[mode]+=1
 elif k=='V':
  assert q[1] not in vals;vals[q[1]]=q[2:]
 elif k=='S':
  assert q[1] not in spines;spines[q[1]]=q[2].split(',')
 elif k=='N':
  assert q[1] not in names
  if q[2]!='anon':assert q[3] in names
  if q[2]=='str':bytes.fromhex(q[4]).decode('utf-8')
  if q[2]=='num':assert str(int(q[4]))==q[4]
  names[q[1]]=q[2:]
 elif k=='L':
  assert q[1] not in levels
  if q[2]=='param':assert q[3] in names
  if q[2] in ('succ','max','imax'):assert all(x in levels for x in q[3:])
  levels[q[1]]=q[2:]
 elif k=='U':
  assert q[1] not in universe_lists and vals[q[1]][0]=='Const'
  if q[2]!='-':assert all(x in levels for x in q[2].split(','))
  universe_lists[q[1]]=q[2]
 elif k=='F':
  assert rootout is None and not stack;rootout=q[1:]
 else:raise AssertionError(line)
assert not stack and len(roots)==2 and rootout
rawt,rawv,t,vt=rootout
assert fs[roots[0]]['l']==t and fs[roots[1]]['res']==vt and t==vt
assert all(q in vals for v in spines.values() for q in v)
print('PASS',ct,'exact pairs',len(memo),'type keys',len(type_cache),'root',rootout)
