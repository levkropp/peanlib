#!/usr/bin/env python3
"""Reify exact quotients, then synthesize signed order scaling identities.
All inputs are elaborated source theorem types; source proof terms are unread."""
import json,re,itertools,hashlib,sys
from pathlib import Path
sys.path[:0]=['modeq-next','cancel-next','div-next']
import mod_solver as M
from signed_tasks import *
from scale_lemmas import full as scale_library
ZERO=['const','Int',0]
def at(op,a,b):return [op,a,b]
def scalar(t):return t==ZERO
def astkey(x):return json.dumps(x,separators=(',',':'))
def add2(a,b):return [add(a[0],b[0]),add(a[1],b[1])]
def neg2(a):return a[1],a[0]
def mul2(a,b):return add(mul(a[0],b[0]),mul(a[1],b[1])),add(mul(a[1],b[0]),mul(a[0],b[1]))
def rawcmp(op,a,b):return ["=" if op=="eq" else op,add(a[0],b[1]),add(a[1],b[0])]
def lt(a,b):return ['lt',a,b]
def codeE(E,vs,qmap):
 if E[0]=='op' and E[2]=='div':return qmap[astkey(E)]
 op,ty,*xs=E
 if op=='var':return vs[len(vs)-1-xs[0]]
 if op=='const':return xs[0],0
 op,*xs=xs;x=codeE(xs[0],vs,qmap)
 if op=='neg':return neg2(x)
 y=codeE(xs[1],vs,qmap)
 if op=='add':return add2(x,y)
 if op=='sub':return add2(x,neg2(y))
 if op=='mul':return mul2(x,y)
 raise ValueError(op)
def polyE(E,n,qnames):
 if E[0]=='op' and E[2]=='div':return M.vv(qnames[astkey(E)])
 op,ty,*xs=E
 if op=='var':return M.vv('x'+str(n-1-xs[0]))
 if op=='const':return M.cn(xs[0])
 op,*xs=xs;x=polyE(xs[0],n,qnames)
 if op=='neg':return M.pminus({},x)
 y=polyE(xs[1],n,qnames)
 return {'add':M.padd,'sub':M.pminus,'mul':M.pp}[op](x,y)
def dif(F,n,qs):
 _,ty,x,y=F
 return M.pminus(polyE(x,n,qs),polyE(y,n,qs))
def cmpF(F,vs,qs):
 op,ty,a,b=F
 return rawcmp(op,codeE(a,vs,qs),codeE(b,vs,qs))
def lterm(E,n):
 op,t,*xs=E
 if op=='var':return 'x'+str(n-1-xs[0])
 if op=='const':return f'({xs[0]}:Int)'
 op,*xs=xs;x=lterm(xs[0],n)
 if op=='neg':return f'(-{x})'
 y=lterm(xs[1],n)
 return f'({x} '+{'add':'+','sub':'-','mul':'*','div':'/'}[op]+f' {y})'
def lc(E,n):
 if E[0]=='op' and E[2]=='div':return f'(encode {lterm(E,n)})'
 op,t,*xs=E
 if op=='var':return f'(encode x{n-1-xs[0]})'
 if op=='const':return f'(natCode {xs[0]})'
 op,*xs=xs;x=lc(xs[0],n)
 if op=='neg':return f'(rawNeg {x})'
 y=lc(xs[1],n)
 if op=='sub':return f'(rawAdd {x} (rawNeg {y}))'
 return f'({"rawAdd" if op=="add" else "rawMul"} {x} {y})'
def lh(E,n):
 if E[0]=='op' and E[2]=='div':return f'(decode_encode {lterm(E,n)})'
 op,t,*xs=E
 if op=='var':return f'(decode_encode x{n-1-xs[0]})'
 if op=='const':return f'(natCode_correct {xs[0]})'
 op,*xs=xs;x=lc(xs[0],n);h=lh(xs[0],n)
 if op=='neg':return f'(neg_correct {x} {h})'
 y=lc(xs[1],n);k=lh(xs[1],n)
 if op=='sub':return f'(add_correct {x} (rawNeg {y}) {h} (neg_correct {y} {k}))'
 return f'({"add_correct" if op=="add" else "mul_correct"} {x} {y} {h} {k})'
def lprop(F,n):
 op,*xs=F
 if op=='dvd':m,a=xs;return f'({lterm(m,n)} ∣ {lterm(a,n)})'
 if op in ('lt','le','eq'):
  ty,a,b=xs
  return f'({lterm(a,n)} '+{'lt':'<','le':'≤','eq':'='}[op]+f' {lterm(b,n)})'
 if op in ('imp','iff'):return '('+lprop(xs[0],n)+{'imp':' → ','iff':' ↔ '}[op]+lprop(xs[1],n)+')'
 raise ValueError(op)
def bridge(F,n):
 op,ty,a,b=F
 fn={'le':'signedLeBridge','lt':'ltBridge','eq':'eqBridge'}[op]
 return f'({fn} {lc(a,n)} {lc(b,n)} {lh(a,n)} {lh(b,n)})'
def stable(F,n):return f'(fun h : ¬¬{lprop(F,n)} => Decidable.byContradiction h)'
def nodes(E):
 if isinstance(E,list):
  if len(E)>2 and E[0]=='op' and E[2]=='div':yield E
  for x in E:yield from nodes(x)
def split(F):
 h=[]
 while F[0]=='imp':h.append(F[1]);F=F[2]
 return h,F

def scale(op,L,R,factor):
 p,n=factor
 return [op,add(mul(L,p),mul(R,n)),add(mul(R,p),mul(L,n))]
def signProof(guard,factor):
 _,gl,gr=guard;p,n=factor
 return rw(n,gl,'ring',rw(p,gr,'ring','hyp'))
def equality_gap_proof(op,fromF,toF,co,graphs,vals,reverse=False):
 _,L,R=fromF;_,l,r=toF;k=V('gap_order')
 left=lambda x:['s',x] if op=='lt' else x
 E=eq(add(left(L),k),R);T=eq(add(left(l),k),r)
 coeffs=[M.pminus({},x) for x in co] if reverse else co
 pr=M.eqproof(T,[*graphs,E],[*coeffs,M.cn(1)],vals)
 return obtain(k,E,'hyp',witness(k,pr))

def make(ast):
 _,tys,F=ast;n=len(tys)
 if not all(t=='Int' for t in tys):raise ValueError('mixed type')
 hyps,concl=split(F)
 if concl[0]!='iff':raise ValueError('not comparison iff')
 U,W=concl[1:]
 if U[0] not in ('le','lt') or U[0]!=W[0]:raise ValueError('not same order')
 op=U[0]
 vs=[(V(f'p{i}'),V(f'n{i}')) for i in range(n)]
 vars=list(itertools.chain.from_iterable(vs));vals={f'x{i}':M.pminus(M.vv(p),M.vv(q)) for i,(p,q) in enumerate(vs)}
 ds=list({astkey(x):x for x in nodes(concl)}.values())
 if not ds:raise ValueError('no div')
 qmap={};qnames={};graphs=[];polys=[];host_graphs=[]
 for i,d in enumerate(ds):
  key=astkey(d);p,q=V(f'qp{i}'),V(f'qn{i}');name=f'q{i}';qmap[key]=(p,q);qnames[key]=name
  vars.extend([p,q]);vals[name]=M.pminus(M.vv(p),M.vv(q))
  a,b=d[3:];dvd=['dvd',b,a]
  if dvd not in hyps:raise ValueError('division lacks exact divisibility premise')
  graph=['eq','Int',a,['op','Int','mul',b,d]]
  graphs.append(cmpF(graph,vs,qmap));polys.append(dif(graph,n,qnames))
  hd='h'+str(hyps.index(dvd))
  eqhost=f'(edivExact {lterm(b,n)} {lterm(a,n)} {hd})'
  host_graphs.append(f'{bridge(graph,n)}.mpr {eqhost}')
 signs=[];factors=[];factorpolys=[];sfpoly=M.cn(1);host_signs=[]
 for j,H in enumerate(hyps):
  if H[0]=='dvd':continue
  if H[0]!='lt':raise ValueError('unsupported hypothesis')
  _,ty,l,r=H
  if scalar(l):factor=codeE(r,vs,qmap);z=polyE(r,n,qnames)
  elif scalar(r):factor=neg2(codeE(l,vs,qmap));z=M.pminus({},polyE(l,n,qnames))
  else:raise ValueError('nonzero comparison guard')
  signs.append(cmpF(H,vs,qmap));factors.append(factor);factorpolys.append(z);sfpoly=M.pp(sfpoly,z)
  host_signs.append(f'{bridge(H,n)}.mpr h{j}')
 if len(factors)!=len(ds):raise ValueError('guard/divisor mismatch')
 u=cmpF(U,vs,qmap);w=cmpF(W,vs,qmap)
 P= dif(U,n,qnames)
 diff=M.pminus(dif(W,n,qnames),M.pp(P,sfpoly))
 co=M.ideal(diff,polys)
 if co is None:raise ValueError('no scaled polynomial relation')
 kvals=[V(f'scale_gap{i}') for i in range(len(signs))]
 signE=[eq(add(['s',g[1]],k),g[2]) for g,k in zip(signs,kvals)]
 v2=dict(vals)
 for i,k in enumerate(kvals):v2[f'k{i}']=M.vv(k)
 H=[M.padd(M.cn(1),M.vv(f'k{i}')) for i in range(len(kvals))]
 Hprod=M.cn(1)
 for h in H:Hprod=M.pp(Hprod,h)
 Csign=[]
 for i in range(len(H)):
  z=P
  for q in factorpolys[:i]:z=M.pp(z,q)
  for q in H[i+1:]:z=M.pp(z,q)
  Csign.append(M.pminus({},z))
 # Verify source comparison using a positive gap product; all conversions below
 # are checked ring proofs, not pre-proved signed-order lemmas.
 _,L,R=u;_,A,B=w
 h=V('hsource');v3=dict(v2);v3['hsource']=M.vv(h)
 hformal=M.vv('hsource')
 if op=='lt':hformal=M.padd(hformal,M.cn(1))
 wh=M.pp(hformal,Hprod)
 if op=='lt':wh=M.pminus(wh,M.cn(1))
 wt=M.toterm(M.subnat(wh,v3))
 assert wt is not None
 preEq=eq(add(['s',L] if op=='lt' else L,h),R)
 targetEq=eq(add(['s',A] if op=='lt' else A,wt),B)
 pf=M.eqproof(targetEq,[*graphs,*signE,preEq],[*co,*Csign,Hprod],v3)
 forward=intro(obtain(h,preEq,'hyp',witness(wt,pf)))
 # Reverse: transfer target gap to natural product-scaled comparison,
 # then cancel a strictly positive product represented as succ of a polynomial.
 hp=M.toterm(M.subnat(Hprod,v2));kp=M.toterm(M.subnat(M.pminus(Hprod,M.cn(1)),v2))
 assert hp is not None and kp is not None
 Lp,Rp=mul(L,hp),mul(R,hp);h2=V('htarget')
 tEq=eq(add(['s',A] if op=='lt' else A,h2),B)
 sEq=eq(add(['s',Lp] if op=='lt' else Lp,h2),Rp)
 negCo=[M.pminus({},x) for x in [*co,*Csign]]
 pf2=M.eqproof(sEq,[*graphs,*signE,tEq],[*negCo,M.cn(1)],v2)
 scaled=[op,Lp,Rp]
 scaledPos=[op,mul(L,['s',kp]),mul(R,['s',kp])]
 rewrite=rw(['s',kp],hp,'ring','hyp')
 if op=='le':
  cancel=have(scaledPos,rewrite,mp(scaledPos,use('mul_le_cancel_pos',L,R,kp),'hyp'))
 else:
  X,Y=scaledPos[1:]
  weak=[ 'le',X,Y ];weak0=['le',L,R];NZ=neg(eq(L,R))
  weakPr=mp(['lt',X,Y],mp(['le',X,['s',X]],use('le_trans',X,['s',X],Y),use('le_succ',X)),'hyp')
  neqPr=intro(mp(eq(X,Y),mp(['lt',X,Y],use('lt_ne',X,Y),'hyp'),rw(L,R,'hyp','ring')))
  final=mp(NZ,mp(weak0,use('lt_of_le_ne',L,R),'hyp'),neqPr)
  cancel=have(scaledPos,rewrite,have(weak,weakPr,have(weak0,mp(weak,use('mul_le_cancel_pos',L,R,kp),'hyp'),final)))
 backward=intro(have(scaled,obtain(h2,tEq,'hyp',witness(h2,pf2)),cancel))
 g=['iff',u,w];pr=both(forward,backward)
 for k,E in reversed(list(zip(kvals,signE))):pr=obtain(k,E,'hyp',pr)
 for A in reversed([*signs,*graphs]):g=imp(A,g);pr=intro(pr)
 ag=lower(alls(vars,g));ap=lower(gens(vars,pr))
 args=' '.join(f'(encode x{i}).pos (encode x{i}).neg' for i in range(n))
 args+=' '+' '.join(f'(encode {lterm(d,n)}).pos (encode {lterm(d,n)}).neg' for d in ds)
 premises=' '.join('('+x+')' for x in [*host_signs,*host_graphs])
 conclusion=f'(stableIffBridge {bridge(U,n)} {bridge(W,n)} {stable(U,n)} {stable(W,n)})'
 introline='  intro '+' '.join(f'h{i}' for i in range(len(hyps)))
 params=' '.join(f'(x{i}:Int)' for i in range(n))
 return ag,ap,params,lprop(F,n),introline,conclusion,args,premises,ds

def main():
 out=Path('div-next/optimized');out.mkdir(exist_ok=True);(out/'tasks').mkdir(exist_ok=True);(out/'proofs').mkdir(exist_ok=True)
 rows=[];fails=[]
 for line in open('div-next/recognized.ndjson'):
  name,ast=json.loads(line)
  try:
   g,p,params,ty,introline,concl,args,premises,ds=make(ast)
   i='divorder_auto_'+hashlib.sha256(json.dumps(g,separators=(',',':')).encode()).hexdigest()[:16]
   alias='divorder_auto_'+re.sub('[^A-Za-z0-9]+','_',name).lower()
   theorem=f'theorem {alias} {params} : {ty} := by\n{introline}\n  exact {concl}.mp (Replay_{i}.exportedNegative {args} {premises})'
   (out/'tasks'/(i+'.json')).write_text(json.dumps(['pa',g,'?'],separators=(',',':'))+'\n')
   (out/'proofs'/(i+'.json')).write_text(json.dumps(['pa',g,p],separators=(',',':'))+'\n')
   rows.append(dict(source=name,id=i,alias=alias,theorem=theorem,ast=ast))
  except (ValueError,KeyError,TypeError,IndexError,AttributeError) as e:fails.append([name,str(e)])
 (out/'proposals.json').write_text(json.dumps(rows,indent=2)+'\n');(out/'failed.json').write_text(json.dumps(fails,indent=2)+'\n')
 print(len(rows),'proposed',len({r['id'] for r in rows}),'pins',len(fails),'unsupported');print([r['source'] for r in rows])
if __name__=='__main__':main()
