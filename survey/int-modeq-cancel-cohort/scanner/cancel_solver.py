import sys,json,hashlib,re,itertools
from pathlib import Path
sys.path.insert(0,'modeq-next')
from mod_solver import *
from cancel_lemma import f as cf,pf as cpf

def solveC(F,vs,vals,n,pre=(),guards=()):
 op,*xs=F
 if op=='imp':
  A,B=xs;at=A[0]
  if at=='not' and A[1][0]=='eq':
   E=equation(A[1],vs);P=difference(A[1],n)
   r=solveC(B,vs,vals,n,pre,(*guards,(P,E)))
   return None if r is None else intro(r)
  if at in ('modeq','dvd'):
   k=len(pre);w='w'+str(k);u,v=V('u'+str(k)),V('v'+str(k))
   E=equation(A,vs,(u,v));P=difference(A,n,w);v2=dict(vals);v2[w]=pminus(vv(u),vv(v))
   r=solveC(B,vs,v2,n,(*pre,(P,E)),guards)
   return None if r is None else intro(obtain(u,ex(v,E),'hyp',obtain(v,E,'hyp',r)))
  if at=='eq':
   r=solveC(B,vs,vals,n,(*pre,(difference(A,n),equation(A,vs))),guards)
   return None if r is None else intro(r)
  return None
 if op=='iff':
  a,b=xs;z=solveC(['imp',a,b],vs,vals,n,pre,guards);w=solveC(['imp',b,a],vs,vals,n,pre,guards)
  return both(z,w) if z is not None and w is not None else None
 if op in ('eq','modeq','dvd'):
  m,a,b=parts(F);P=difference(F,n);G=[x[0] for x in pre]
  if m is not None:G=[formal(m,n),*G]
  res=ideal(P,G)
  if res is not None:
   if m is None:return eqproof(equation(F,vs),[x[1] for x in pre],res,vals)
   wc=splitpoly(subnat(res[0],vals));E=equation(F,vs,wc)
   pr=eqproof(E,[x[1] for x in pre],res[1:],vals)
   return witness(wc[0],witness(wc[1],pr))
  for factor,guard in guards:
   gs=[pp(formal(m,n),factor),*[x[0] for x in pre]] if m is not None else G
   res=ideal(pp(P,factor),gs)
   if res is None:continue
   wc=splitpoly(subnat(res[0],vals)) if m is not None else None
   E=equation(F,vs,wc);_,L,R=E;_,p,q=guard
   mult=eq(add(mul(L,p),mul(R,q)),add(mul(R,p),mul(L,q)))
   pr=eqproof(mult,[x[1] for x in pre],res[1:] if m is not None else res,vals)
   result=mp(mult,mp(neg(guard),use('signed_factor_cancel',p,q,L,R),'hyp'),pr)
   return witness(wc[0],witness(wc[1],result)) if wc else result
 return None

def main():
 out=Path('cancel-next/auto');out.mkdir(exist_ok=True);(out/'tasks').mkdir(exist_ok=True);(out/'proofs').mkdir(exist_ok=True)
 rows=[];failed=[]
 for line in open('modeq-next/recognized.ndjson'):
  name,ast=json.loads(line);_,tys,F=ast;n=len(tys)
  if name not in {x[0] for x in json.load(open('modeq-next/auto/failed.json'))}:continue
  if not all(t=='Int' for t in tys):continue
  vs=[(V(f'p{i}'),V(f'n{i}')) for i in range(n)];vars=list(itertools.chain.from_iterable(vs));vals={f'x{i}':pminus(vv(p),vv(q)) for i,(p,q) in enumerate(vs)}
  try:
   f=formula(F,vs);pr=solveC(F,vs,vals,n)
   if pr is None:failed.append([name,'outside cancellative polynomial witness solver']);continue
   g=lower(alls(vars,f));p=['library',[['signed_factor_cancel',lower(cf),lower(cpf)]],lower(gens(vars,pr))]
   id='modeq_cancel_'+hashlib.sha256(json.dumps(g,separators=(',',':')).encode()).hexdigest()[:16]
   alias='modeq_cancel_'+re.sub('[^A-Za-z0-9]+','_',name).lower()+('_prime' if name.endswith("'") else '')
   args=' '.join(f'(encode x{i}).pos (encode x{i}).neg' for i in range(n))
   params=' '.join(f'(x{i}:Int)' for i in range(n))
   host=f'theorem {alias} {params} : {lp(F,n)} := by\n  exact {bridge(F,n)}.mp (Replay_{id}.exportedNegative {args})'
   (out/'tasks'/(id+'.json')).write_text(json.dumps(['pa',g,'?'],separators=(',',':'))+'\n')
   (out/'proofs'/(id+'.json')).write_text(json.dumps(['pa',g,p],separators=(',',':'))+'\n')
   rows.append(dict(source=name,id=id,alias=alias,theorem=host,ast=ast))
  except (ValueError,KeyError,IndexError,AttributeError,TypeError) as e:failed.append([name,str(e)])
 (out/'proposals.json').write_text(json.dumps(rows,indent=2)+'\n')
 (out/'failed.json').write_text(json.dumps(failed,indent=2)+'\n')
 print(len(rows),'proposed',len({r['id'] for r in rows}),'unique pins',len(failed),'unsupported')
 print([r['source'] for r in rows])
if __name__=='__main__':main()
