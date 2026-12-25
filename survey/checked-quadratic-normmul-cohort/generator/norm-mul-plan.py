from pathlib import Path
import json,itertools
w=Path(__file__).parent
v=lambda x:['v',x]; add=lambda a,b:['add',a,b]; neg=lambda a:['neg',a]; sub=lambda a,b:['sub',a,b]; mul=lambda a,b:['mul',a,b]
d,x,y,u,z=map(v,['d','x','y','u','v'])
def norm(a,b):return sub(mul(a,a),mul(mul(d,b),b))
left=norm(add(mul(x,u),mul(mul(d,y),z)),add(mul(x,z),mul(y,u))); right=mul(norm(x,y),norm(u,z))
def variables(e,arr):
 if e[0]=='v':
  if e[1] not in arr:arr.append(e[1])
 elif e[0]!='c':
  for s in e[1:]:variables(s,arr)
 return arr
vs=variables(right,variables(left,[])); print('variables',vs)
cases=list(itertools.product([0,1],repeat=len(vs))); row=dict(source='Zsqrtd.norm_mul',alias='norm_mul',type='{d:Int} (n m:Zsqrtd d) : qnorm(qmul n m)=qnorm n*qnorm m',components=[[left,right]],indices=list(range(len(cases))),pair=False)
(w/'norm-mul-plan.json').write_text(json.dumps(dict(batch='normmul',rows=[row],claims=[[left,right] for _ in cases],cases=cases,variables=vs),indent=2)+'\n')
