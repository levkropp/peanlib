import json,re,hashlib,itertools,sys
from pathlib import Path
sys.path[:0]=['modeq-next','cancel-next','div-next']
import mod_solver as M
from cancel_solver import solveC
from cancel_lemma import f as cf,pf as cpf
from div_order_solver import lterm as old_lterm,lc as old_lc,lh as old_lh
from signed_tasks import *
def astkey(x):return json.dumps(x,separators=(',',':'))
def term(op,a,b):return ['op','Int',op,a,b]
def modeq(m,a,b):return ['modeq',m,a,b]
def eqF(a,b):return ['eq','Int',a,b]
def dvd(m,a):return ['dvd',m,a]
def mod(a,b):return term('mod',a,b)
def div(a,b):return term('div',a,b)
def mulF(a,b):return term('mul',a,b)
def addF(a,b):return term('add',a,b)
def decomp(a,b):return eqF(a,addF(mod(a,b),mulF(b,div(a,b))))
def source_conclusion(F):
 h=[]
 while F[0]=='imp':h.append(F[1]);F=F[2]
 return h,F
def ismod(E):return isinstance(E,list) and len(E)>2 and E[0]=='op' and E[2]=='mod'
def isdiv(E):return isinstance(E,list) and len(E)>2 and E[0]=='op' and E[2]=='div'
def rem_eq(F):
 if F[0]=='modeq':
  _,m,a,b=F;return eqF(mod(a,m),mod(b,m))
 if F[0] in ('imp','iff','and','or','not'):return [F[0],*[rem_eq(x) for x in F[1:]]]
 return F

def lt(E,n):
 op,t,*xs=E
 if op=='var':return 'x'+str(n-1-xs[0])
 if op=='const':return f'({xs[0]}:Int)'
 op,*xs=xs;x=lt(xs[0],n)
 if op=='neg':return f'(-{x})'
 y=lt(xs[1],n)
 return f'({x} '+{'add':'+','sub':'-','mul':'*','div':'/','mod':'%'}[op]+f' {y})'
def lc(E,n):
 if isdiv(E) or ismod(E):return f'(encode {lt(E,n)})'
 op,t,*xs=E
 if op=='var':return f'(encode x{n-1-xs[0]})'
 if op=='const':return f'(natCode {xs[0]})'
 op,*xs=xs;x=lc(xs[0],n)
 if op=='neg':return f'(rawNeg {x})'
 y=lc(xs[1],n)
 if op=='sub':return f'(rawAdd {x} (rawNeg {y}))'
 return f'({"rawAdd" if op=="add" else "rawMul"} {x} {y})'
def lh(E,n):
 if isdiv(E) or ismod(E):return f'(decode_encode {lt(E,n)})'
 op,t,*xs=E
 if op=='var':return f'(decode_encode x{n-1-xs[0]})'
 if op=='const':return f'(natCode_correct {xs[0]})'
 op,*xs=xs;x=lc(xs[0],n);h=lh(xs[0],n)
 if op=='neg':return f'(neg_correct {x} {h})'
 y=lc(xs[1],n);k=lh(xs[1],n)
 if op=='sub':return f'(add_correct {x} (rawNeg {y}) {h} (neg_correct {y} {k}))'
 return f'({"add_correct" if op=="add" else "mul_correct"} {x} {y} {h} {k})'
def lp(F,n):
 op,*xs=F
 if op=='modeq':
  m,a,b=xs;return f'(Int.ModEq {lt(m,n)} {lt(a,n)} {lt(b,n)})'
 if op=='dvd':m,a=xs;return f'({lt(m,n)} ∣ {lt(a,n)})'
 if op in ('eq','lt','le'):
  ty,a,b=xs;return f'({lt(a,n)} '+{'eq':'=','lt':'<','le':'≤'}[op]+f' {lt(b,n)})'
 if op=='not':return f'(¬ {lp(xs[0],n)})'
 return '('+lp(xs[0],n)+{'imp':' → ','iff':' ↔ ','and':' ∧ ','or':' ∨ '}[op]+lp(xs[1],n)+')'
def stable(F,n):
 op,*xs=F
 if op=='modeq':m,a,b=xs;return f'(stableModEq {lt(m,n)} {lt(a,n)} {lt(b,n)})'
 if op=='dvd':m,a=xs;return f'(stableDvd {lt(m,n)} {lt(a,n)})'
 if op=='eq':return f'(fun h : ¬¬{lp(F,n)} => Decidable.byContradiction h)'
 if op=='not':return f'(fun h : ¬¬{lp(F,n)} => fun p => h (fun np => np p))'
 raise ValueError('stable non-atomic')
def bridge(F,n):
 op,*xs=F
 if op=='modeq':return f'(modEqBridge {" ".join(lc(x,n) for x in xs)} {" ".join(lh(x,n) for x in xs)})'
 if op=='dvd':return f'(dvdBridge {" ".join(lc(x,n) for x in xs)} {" ".join(lh(x,n) for x in xs)})'
 if op=='eq':
  ty,a,b=xs;return f'(eqBridge {lc(a,n)} {lc(b,n)} {lh(a,n)} {lh(b,n)})'
 if op=='not':return f'(not_congr {bridge(xs[0],n)})'
 if op=='iff':return f'(stableIffBridge {bridge(xs[0],n)} {bridge(xs[1],n)} {stable(xs[0],n)} {stable(xs[1],n)})'
 if op=='imp':return f'(congrImp {bridge(xs[0],n)} {bridge(xs[1],n)})'
 raise ValueError(op)

def allterms(E):
 if isinstance(E,list):
  for x in E:yield from allterms(x)
  if ismod(E) or isdiv(E):yield E

def make(name,ast):
 _,tys,F=ast;n=len(tys)
 if not all(t=='Int' for t in tys):raise ValueError('mixed type')
 oldhyps,oldconcl=source_conclusion(F)
 # Source-known definitional conversions: equality of remainder terms is exactly Int.ModEq.
 if name in ('Int.ext_ediv_modEq','Int.modEq_iff_eq_of_div_eq','Int.ModEq.eq'):
  hyps=[rem_eq(h) for h in oldhyps];concl=rem_eq(oldconcl)
 else:
  hyps=oldhyps[:];concl=oldconcl
 if concl[0]=='eq' and ismod(concl[2]) and ismod(concl[3]) and concl[2][4]==concl[3][4]:
  a,b=concl[2:];concl=modeq(a[4],a[3],b[3])
 # Discover each operand pair; exact quotient graphs available from explicit divisibility premises.
 exprs=[*hyps,concl];pairs={}
 for t in allterms(exprs):
  a,b=t[3:];key=(astkey(a),astkey(b))
  if key not in pairs:pairs[key]=[a,b,False]
  if ismod(t):pairs[key][2]=True
 computed=[];graphs=[];graphProofs=[];remove=set()
 for a,b,rem_used in pairs.values():
  q=div(a,b);r=mod(a,b);computed.append(q)
  hd=dvd(b,a)
  if hd in oldhyps and not rem_used:
   G=eqF(a,mulF(b,q));graphs.append(G)
   j=oldhyps.index(hd);remove.add(j)
   graphProofs.append(f'{bridge(G,n)}.mpr (edivExact {lt(b,n)} {lt(a,n)} h{j})')
  else:
   computed.append(r);G=decomp(a,b);graphs.append(G)
   graphProofs.append(f'{bridge(G,n)}.mpr (edivDecompose {lt(a,n)} {lt(b,n)})')
 # transform all source variables into a single extended de Bruijn context
 k=len(computed);N=n+k;index={astkey(x):i for i,x in enumerate(computed)}
 assert len(index)==k
 def reify(E):
  if isdiv(E) or ismod(E):
   return ['var','Int',k-1-index[astkey(E)]]
  if isinstance(E,list):
   if E[0]=='var':return ['var',E[1],E[2]+k]
   return [reify(x) for x in E]
  return E
 remaining=[(j,A) for j,A in enumerate(hyps) if j not in remove]
 r=concl
 for A in reversed([*graphs,*[x[1] for x in remaining]]):r=['imp',A,r]
 R=reify(r);vs=[(V(f'p{i}'),V(f'n{i}')) for i in range(N)]
 vals={f'x{i}':M.pminus(M.vv(p),M.vv(q)) for i,(p,q) in enumerate(vs)}
 vars=list(itertools.chain.from_iterable(vs))
 pr=solveC(R,vs,vals,N)
 if pr is None:raise ValueError('no polynomial graph certificate')
 g=lower(alls(vars,M.formula(R,vs)));pf=['library',[['signed_factor_cancel',lower(cf),lower(cpf)]],lower(gens(vars,pr))]
 params=' '.join(f'(x{i}:Int)' for i in range(n))
 args=' '.join(f'(encode {x}).pos (encode {x}).neg' for x in [*[f'x{i}' for i in range(n)],*[lt(d,n) for d in computed]])
 prem=' '.join('('+x+')' for x in [*graphProofs,*[f'{bridge(A,n)}.mpr h{j}' for j,A in remaining]])
 introline='  intro '+' '.join(f'h{i}' for i in range(len(oldhyps))) if oldhyps else ''
 return g,pf,params,lp(F,n),introline,bridge(concl,n),args,prem

def main():
 out=Path('div-poly-next/auto');out.mkdir(exist_ok=True);(out/'tasks').mkdir(exist_ok=True);(out/'proofs').mkdir(exist_ok=True)
 rows=[];fails=[]
 excluded={x['source'] for x in json.load(open('div-next/auto/proposals.json'))}
 for line in open('div-next/recognized.ndjson'):
  name,ast=json.loads(line)
  if name in excluded:continue
  try:
   g,p,params,ty,introline,concl,args,premises=make(name,ast)
   i='divpoly_auto_'+hashlib.sha256(json.dumps(g,separators=(',',':')).encode()).hexdigest()[:16]
   alias='divpoly_auto_'+re.sub('[^A-Za-z0-9]+','_',name).lower()
   theorem=f'theorem {alias} {params} : {ty} := by\n{introline}\n  exact {concl}.mp (Replay_{i}.exportedNegative {args} {premises})'
   (out/'tasks'/(i+'.json')).write_text(json.dumps(['pa',g,'?'],separators=(',',':'))+'\n')
   (out/'proofs'/(i+'.json')).write_text(json.dumps(['pa',g,p],separators=(',',':'))+'\n')
   rows.append(dict(source=name,id=i,alias=alias,theorem=theorem,ast=ast))
  except (ValueError,KeyError,TypeError,IndexError,AttributeError) as e:fails.append([name,str(e)])
 (out/'proposals.json').write_text(json.dumps(rows,indent=2)+'\n');(out/'failed.json').write_text(json.dumps(fails,indent=2)+'\n')
 print(len(rows),'proposed',len({r['id'] for r in rows}),'pins',len(fails),'unsupported');print([r['source'] for r in rows]);print(fails)
if __name__=='__main__':main()
