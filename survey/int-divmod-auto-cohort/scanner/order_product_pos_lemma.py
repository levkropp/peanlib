import sys,json
sys.path.insert(0,'peanlib-public/survey/signed-rational')
from signed_tasks import *
p,n,q,m,k,l=(V(x) for x in ['p','n','q','m','k','l'])
def lt(a,b):return ['lt',a,b]
P=add(mul(p,q),mul(n,m));N=add(mul(n,q),mul(p,m))
f=alls([p,n,q,m],imp(lt(n,p),imp(lt(m,q),lt(N,P))))
A=eq(add(['s',n],k),p);B=eq(add(['s',m],l),q)
pr=witness(add(add(k,l),mul(k,l)),rw(p,add(['s',n],k),symm('hyp'),rw(q,add(['s',m],l),symm('hyp'),'ring')))
pf=gens([p,n,q,m],intro(intro(obtain(k,A,'hyp',obtain(l,B,'hyp',pr)))))
if __name__=='__main__':
 from pathlib import Path
 Path('div-next/signed_mul_pos.task.json').write_text(json.dumps(['pa',lower(f),'?'],separators=(',',':'))+'\n')
 Path('div-next/signed_mul_pos.proof.json').write_text(json.dumps(['pa',lower(f),lower(pf)],separators=(',',':'))+'\n')
