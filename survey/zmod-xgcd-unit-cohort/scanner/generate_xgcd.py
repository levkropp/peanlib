import sys,json,hashlib
from pathlib import Path
sys.path[:0]=['peanlib-public/survey/signed-rational']
from signed_tasks import *
x,y,q,sp,sn,tp,tn,up,un,vp,vn=(V(s) for s in ['x','y','q','sp','sn','tp','tn','up','un','vp','vn'])
X=(x,0);Y=(y,0);Q=(q,0);S=(sp,sn);T=(tp,tn);U=(up,un);Vv=(vp,vn)
A=lambda a,b:add_raw(*a,*b)
M=lambda a,b:mul_raw(*a,*b)
N=lambda a:(a[1],a[0])
D=lambda a,b:A(a,N(b))
L=A(M(X,D(U,M(Q,S))),M(Y,D(Vv,M(Q,T))))
R=D(A(M(X,U),M(Y,Vv)),M(Q,A(M(X,S),M(Y,T))))
F=equiv(*L,*R)
vs=[x,y,q,sp,sn,tp,tn,up,un,vp,vn]
f=lower(alls(vs,F));p=lower(gens(vs,'ring'))
w=Path('zmod-xgcd-next/auto');id='zxgcd_auto_'+hashlib.sha256(json.dumps(f,separators=(',',':')).encode()).hexdigest()[:16];(w/'tasks'/(id+'.json')).write_text(json.dumps(['pa',f,'?'],separators=(',',':'))+'\n');(w/'proofs'/(id+'.json')).write_text(json.dumps(['pa',f,p],separators=(',',':'))+'\n');(w/'proposals.json').write_text(json.dumps([dict(id=id)],indent=2)+'\n');print(id)
