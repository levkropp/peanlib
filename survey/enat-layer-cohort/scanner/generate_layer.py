import sys,json,hashlib
from pathlib import Path
sys.path[:0]=['peanlib-public/survey/signed-rational']
from signed_tasks import *
x,y,z,c,v,d,k=(V(s) for s in ['x','y','z','c','v','d','k'])
su=lambda x:['s',x]
lt=lambda x,y:['lt',x,y]
rows=[]
def save(label,vs,F,P):
 f=lower(alls(vs,F));p=lower(gens(vs,P));w=Path('enat-layer-next/auto');id='enatl_'+label+'_'+hashlib.sha256(json.dumps(f,separators=(',',':')).encode()).hexdigest()[:12];(w/'tasks'/(id+'.json')).write_text(json.dumps(['pa',f,'?'],separators=(',',':'))+'\n');(w/'proofs'/(id+'.json')).write_text(json.dumps(['pa',f,p],separators=(',',':'))+'\n');rows.append(dict(id=id,label=label))
# Code c=v+1 iff equality of finite values: c=d+1 iff v=d.
A=eq(c,su(v));B=eq(c,su(d));Q=eq(add(v,1),add(d,1))
Pf=have(Q,trans(su(v),'ring',trans(c,symm('hyp'),trans(su(d),'hyp','ring'))),mp(Q,use('add_right_cancel',v,d,1),'hyp'))
Pb=trans(su(v),'hyp',congr(z,su(z),v,d,'hyp'))
save('liftcode',[c,v,d],imp(A,['iff',B,eq(v,d)]),intro(both(intro(Pf),intro(Pb))))
# n≤m iff n<m+1
A=eq(add(x,k),y);B=eq(add(su(x),k),su(y))
P1=obtain(k,A,'hyp',witness(k,trans(su(add(x,k)),'ring',congr(z,su(z),add(x,k),y,'hyp'))))
Q=eq(add(add(x,k),1),add(y,1))
P2=obtain(k,B,'hyp',have(Q,trans(add(su(x),k),'ring',trans(su(y),'hyp','ring')),witness(k,mp(Q,use('add_right_cancel',add(x,k),y,1),'hyp'))))
save('succshift',[x,y],['iff',le(x,y),lt(x,su(y))],both(intro(P1),intro(P2)))
# A concrete code successor never equals its input; witness by canonical order.
save('succpos',[x],lt(x,su(x)),witness(0,'ring'))
Path('enat-layer-next/auto/proposals.json').write_text(json.dumps(rows,indent=2)+'\n');print(rows)
