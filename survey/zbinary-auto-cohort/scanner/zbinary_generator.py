#!/usr/bin/env python3
"""Conservative ZNum signed algebra via universal raw natural coordinates."""
import json,sys,hashlib,re
from pathlib import Path
sys.path[:0]=['binary-next','signed-auto']
from binary_generator import *
def zt(E,vs):
 op,ty,*xs=E
 if ty!='ZNum':raise ValueError(ty)
 if op=='var':return vs[len(vs)-1-xs[0]]
 if op=='const':return xs[0],0
 op,*xs=xs
 if op in ('zpos','zneg','toZNum','toZNumNeg'):
  a=bt(xs[0],vs)
  return (0,a) if op in ('zneg','toZNumNeg') else (a,0)
 a,b=zt(xs[0],vs)
 if op=='neg':return b,a
 if op=='succ':return add(a,1),add(b,0)
 if op=='pred':return add(a,0),add(b,1)
 if op=='bit0':return add(a,a),add(b,b)
 if op=='bit1':return add(add(a,a),1),add(add(b,b),0)
 if op=='bitm1':return add(add(a,a),0),add(add(b,b),1)
 raise ValueError(op)

def zf(F,vs):
 op,*xs=F
 if op=='eq':
  ty,x,y=xs
  if ty!='ZNum':return bf(F,vs)
  a,b=zt(x,vs);c,d=zt(y,vs)
  return eq(add(a,d),add(b,c))
 if op=='iff':return ['iff',*[zf(x,vs) for x in xs]]
 raise ValueError(op)
def zterm(E,n):
 op,ty,*xs=E
 if ty!='ZNum':return lterm(E,n)
 if op=='var':return 'x'+str(n-1-xs[0])
 if op=='const':
  assert xs[0]==0
  return 'ZNum.zero'
 op,*xs=xs;x=zterm(xs[0],n)
 if op=='neg':return f'(-{x})'
 fun={'zpos':'ZNum.pos','zneg':'ZNum.neg','toZNum':'Num.toZNum','toZNumNeg':'Num.toZNumNeg'}.get(op,'ZNum.'+op)
 return f'({fun} {x})'
def lv(E,n):
 op,ty,*xs=E
 if op=="var":return f'({"pVal" if ty=="PosNum" else "nVal"} {lterm(E,n)})' if ty!="Nat" else lterm(E,n)
 if op=="const":return str(xs[0])
 op,*xs=xs
 if op=="succ":return f"({lv(xs[0],n)}+1)"
 raise ValueError(op)

def zcode(E,n):
 op,ty,*xs=E
 if op=='var':return '(zCode '+zterm(E,n)+')'
 if op=='const':return f'(natCode {xs[0]})'
 op,*xs=xs
 if op in ('zpos','zneg','toZNum','toZNumNeg'):
  x=lterm(xs[0],n)
  z=f"(natCode {lv(xs[0],n)})"
  return f'(rawNeg {z})' if op in ('zneg','toZNumNeg') else z
 a=zcode(xs[0],n)
 if op=='neg':return f'(rawNeg {a})'
 if op=='succ':return f'(rawAdd {a} (natCode 1))'
 if op=='pred':return f'(rawAdd {a} (rawNeg (natCode 1)))'
 if op=='bit0':return f'(rawAdd {a} {a})'
 if op=='bit1':return f'(rawAdd (rawAdd {a} {a}) (natCode 1))'
 if op=='bitm1':return f'(rawAdd (rawAdd {a} {a}) (rawNeg (natCode 1)))'
 raise ValueError(op)
def zproof(E,n):
 op,ty,*xs=E
 if op=='var':return 'rfl'
 if op=='const':return 'zeroZVal'
 op,*xs=xs
 if op in ('zpos','zneg','toZNum','toZNumNeg'):
  x=lterm(xs[0],n);h=lproof(xs[0],n)
  fun={"zpos":"zpVal","zneg":"znVal","toZNum":"toZVal'","toZNumNeg":"toZNVal'"}[op]
  return f"({fun} {x} {h})"
 x=zterm(xs[0],n);a=zcode(xs[0],n);h=zproof(xs[0],n)
 return f'(z{op[0].upper()+op[1:]}Val {x} {a} {h})'
def zprop(F,n):
 op,*xs=F
 if op=='eq':return '('+zterm(xs[1],n)+' = '+zterm(xs[2],n)+')'
 if op=='iff':return '('+zprop(xs[0],n)+' ↔ '+zprop(xs[1],n)+')'
 raise ValueError(op)
def zbridge(F,n):
 op,*xs=F
 if op=='eq':
  ty,x,y=xs
  if ty!='ZNum':return bbridge(F,n)
  return f'(zEq {zterm(x,n)} {zterm(y,n)} {zcode(x,n)} {zcode(y,n)} {zproof(x,n)} {zproof(y,n)})'
 if op=='iff':return f'(iffBridge {zbridge(xs[0],n)} {zbridge(xs[1],n)})'
 raise ValueError(op)
def zsolve(F):
 S=solve(F)
 if S:return S
 if F[0]=="iff":
  A,B=F[1:];a,b=A[1:];c,d=B[1:]
  if A[0]==B[0]=="=" and not gap(a,c) and not gap(b,d):
   return True,both(intro(trans(a,"ring",trans(b,"hyp","ring"))),intro(trans(c,"ring",trans(d,"hyp","ring"))))
 return None
def main():
 out=Path('znum-next/auto');out.mkdir(exist_ok=True);(out/'tasks').mkdir(exist_ok=True);(out/'proofs').mkdir(exist_ok=True)
 rows=[];failed=[]
 for l in open('znum-next/recognized.ndjson'):
  name,ast=json.loads(l);_,tys,F=ast;n=len(tys)
  if not all(t in ('Nat','PosNum','Num','ZNum') for t in tys):continue
  vs=[];vars=[];args=[]
  for i,t in enumerate(tys):
   if t=='ZNum':
    p,q=V(f'p{i}'),V(f'n{i}')
    vars.extend([p,q]);vs.append((p,q));args.extend([f'(zCode x{i}).pos',f'(zCode x{i}).neg'])
   else:
    v=V(f'v{i}');vs.append(v);vars.append(v);args.append(f'({"pVal" if t=="PosNum" else "nVal"} x{i})' if t!='Nat' else f'x{i}')
  try:
   f=zf(F,vs);r=zsolve(f)
   if not r or not r[0]:failed.append([name,'no polynomial certificate']);continue
   pf=r[1];goal=lower(alls(vars,f));proof=lower(gens(vars,pf))
   params=' '.join(f'(x{i}:{t})' for i,t in enumerate(tys))
   id='zbinary_auto_'+hashlib.sha256(json.dumps(goal,separators=(',',':')).encode()).hexdigest()[:16]
   alias='zbinary_auto_'+re.sub('[^A-Za-z0-9]+','_',name).lower()
   host=f'theorem {alias} {params} : {zprop(F,n)} := by\n  exact {zbridge(F,n)}.mp (Replay_{id}.exportedNegative {" ".join(args)})'
   (out/'tasks'/(id+'.json')).write_text(json.dumps(['pa',goal,'?'],separators=(',',':'))+'\n')
   (out/'proofs'/(id+'.json')).write_text(json.dumps(['pa',goal,proof],separators=(',',':'))+'\n')
   rows.append(dict(source=name,id=id,alias=alias,theorem=host,ast=ast))
  except (ValueError,KeyError,AssertionError) as e:failed.append([name,str(e)])
 (out/'proposals.json').write_text(json.dumps(rows,indent=2)+'\n')
 (out/'failed.json').write_text(json.dumps(failed,indent=2)+'\n')
 print(len(rows),'proposed source ports with',len({r['id'] for r in rows}),'distinct task pins',len(failed),'unsupported')
 print([r['source'] for r in rows])
if __name__=='__main__':main()
