#!/usr/bin/env python3
"""Reify exact quotients, then synthesize signed order scaling identities.
All inputs are elaborated source theorem types; source proof terms are unread."""
import json,re,itertools,hashlib,sys
from pathlib import Path
sys.path[:0]=['modeq-next','cancel-next','div-next']
import mod_solver as M
from signed_tasks import *
from scale_lemmas import full as scale_library
from product_pos_lemma import f as pos_f,pf as pos_pf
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
 signs=[];factors=[];sfpoly=M.cn(1);host_signs=[]
 for j,H in enumerate(hyps):
  if H[0]=='dvd':continue
  if H[0]!='lt':raise ValueError('unsupported hypothesis')
  _,ty,l,r=H
  if scalar(l):factor=codeE(r,vs,qmap);z=polyE(r,n,qnames)
  elif scalar(r):factor=neg2(codeE(l,vs,qmap));z=M.pminus({},polyE(l,n,qnames))
  else:raise ValueError('nonzero comparison guard')
  signs.append(cmpF(H,vs,qmap));factors.append(factor);sfpoly=M.pp(sfpoly,z)
  host_signs.append(f'{bridge(H,n)}.mpr h{j}')
 if len(factors)!=len(ds):raise ValueError('guard/divisor mismatch')
 u=cmpF(U,vs,qmap);w=cmpF(W,vs,qmap);chain=[u]
 positive=[signProof(g,f) for g,f in zip(signs,factors)]
 if len(factors)==2:
  p,n1=factors[0];q,m=factors[1]
  proofPos=mp(lt(m,q),mp(lt(n1,p),use('signed_mul_pos',p,n1,q,m),positive[0]),positive[1])
  factors=[mul2(factors[0],factors[1])];positive=[proofPos]
 for f in factors:chain.append(scale(op,*chain[-1][1:],f))
 scaled=chain[-1]
 diff=M.pminus(dif(W,n,qnames),M.pp(dif(U,n,qnames),sfpoly))
 co=M.ideal(diff,polys)
 if co is None:raise ValueError('no scaled polynomial relation')
 forward=equality_gap_proof(op,scaled,w,co,graphs,vals)
 for j in reversed(range(len(factors))):
  before,after=chain[j:j+2];p,q=factors[j];L,R=before[1:]
  lemma='signed_'+op+'_scale_forward'
  pr=mp(before,mp(lt(q,p),use(lemma,p,q,L,R),positive[j]),'hyp')
  forward=have(after,pr,forward)
 forward=intro(forward)
 # Prove target implication backwards: target comparison -> scaled comparison -> original.
 backward='hyp'
 for j in range(len(factors)):
  before,after=chain[j:j+2];p,q=factors[j];L,R=before[1:]
  lemma='signed_'+op+'_scale_backward'
  pr=mp(after,mp(lt(q,p),use(lemma,p,q,L,R),positive[j]),'hyp')
  backward=have(before,pr,backward)
 backward=intro(have(scaled,equality_gap_proof(op,w,scaled,co,graphs,vals,True),backward))
 g=['iff',u,w];pr=both(forward,backward)
 for A in reversed([*signs,*graphs]):g=imp(A,g);pr=intro(pr)
 ag=lower(alls(vars,g));lib=scale_library if op=='lt' else scale_library[1:3];lib=lib+[['signed_mul_pos',lower(pos_f),lower(pos_pf)]] if len(signs)==2 else lib;ap=['library',lib,lower(gens(vars,pr))]
 args=' '.join(f'(encode x{i}).pos (encode x{i}).neg' for i in range(n))
 args+=' '+' '.join(f'(encode {lterm(d,n)}).pos (encode {lterm(d,n)}).neg' for d in ds)
 premises=' '.join('('+x+')' for x in [*host_signs,*host_graphs])
 conclusion=f'(stableIffBridge {bridge(U,n)} {bridge(W,n)} {stable(U,n)} {stable(W,n)})'
 introline='  intro '+' '.join(f'h{i}' for i in range(len(hyps)))
 params=' '.join(f'(x{i}:Int)' for i in range(n))
 return ag,ap,params,lprop(F,n),introline,conclusion,args,premises,ds

def main():
 out=Path('div-next/single-scale');out.mkdir(exist_ok=True);(out/'tasks').mkdir(exist_ok=True);(out/'proofs').mkdir(exist_ok=True)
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
