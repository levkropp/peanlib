import sys,json,hashlib
from pathlib import Path
sys.path[:0]=['peanlib-public/survey/signed-rational','modeq-next']
from signed_tasks import *
import mod_solver as M
m,a,b,c,d,u,v=(V(x) for x in ['m','a','b','c','d','u','v'])
def codeEq(A,B):return eq(add(A[0],B[1]),add(A[1],B[0]))
def rawMul(A,B):return add(mul(A[0],B[0]),mul(A[1],B[1])),add(mul(A[1],B[0]),mul(A[0],B[1]))
def rawAdd(A,B):return add(A[0],B[0]),add(A[1],B[1])
def congEq(N,A,B,U,V):return codeEq(A,rawAdd(B,rawMul(N,(U,V))))
def C(N,A,B):return ex(u,ex(v,congEq(N,A,B,u,v)))
P=(m,0);N=(0,m);A=(a,b);B=(c,d)
F=C(P,A,B);G=C(N,A,B)
def cross(P,N):
 E=congEq(P,A,B,u,v);T=congEq(N,A,B,v,u)
 pr=M.eqproof(T,[E],[M.cn(1)],{})
 return intro(obtain(u,ex(v,E),'hyp',obtain(v,E,'hyp',witness(v,witness(u,pr)))))
modf=alls([m,a,b,c,d],conj(['iff',F,F],['iff',F,G]))
modp=gens([m,a,b,c,d],both(both(intro('hyp'),intro('hyp')),both(cross(P,N),cross(N,P))))
# absolute value of any integer is congruent mod 2 to the integer.
Q=(2,0);F0=C(Q,P,P);F1=C(Q,P,N)
absf=alln(m,conj(F0,F1));absp=gen(m,both(witness(0,witness(0,'ring')),witness(m,witness(0,'ring'))))
out=Path('absmod-next/auto');out.mkdir(exist_ok=True);(out/'tasks').mkdir(exist_ok=True);(out/'proofs').mkdir(exist_ok=True)
rows=[]
for name,formula,proof,normal in [('Int.modEq_natAbs',modf,modp,False),('Int.modEq_abs',modf,modp,True),('Int.abs_modEq_two',absf,absp,True)]:
 g=lower(formula);p=lower(proof);id='absmod_auto_'+hashlib.sha256(json.dumps(g,separators=(',',':')).encode()).hexdigest()[:16]
 alias='absmod_auto_'+name.replace('.','_').lower()
 if name=='Int.abs_modEq_two':
  normalized='∀ (a:Int), Int.ModEq 2 (iabs a) a'
  th=f'''theorem {alias} : {normalized} := by
  intro a
  rw [iabsMagnitude]
  cases a with
  | ofNat m =>
    have H := Replay_{id}.exportedNegative m
    apply Decidable.byContradiction
    intro no
    exact H (fun p _ => no ((modEqBridge (natCode 2) (natCode m) (natCode m) (natCode_correct 2) (natCode_correct m) (natCode_correct m)).mp p))
  | negSucc m =>
    have H := Replay_{id}.exportedNegative (m+1)
    apply Decidable.byContradiction
    intro no
    exact H (fun _ p => no ((modEqBridge (natCode 2) (natCode (m+1)) (rawNeg (natCode (m+1))) (natCode_correct 2) (natCode_correct _) (Peanis.Analysis.Difference.neg m)).mp p))'''
 else:
  normalized='∀ (n a b:Int), Int.ModEq '+('(iabs n)' if normal else '(n.natAbs:Int)')+' a b ↔ Int.ModEq n a b'
  th=f'''theorem {alias} : {normalized} := by
  intro n a b
  {'rw [iabsMagnitude]' if normal else ''}
  cases n with
  | ofNat m =>
    have H := Replay_{id}.exportedNegative m (encode a).pos (encode a).neg (encode b).pos (encode b).neg
    let e := modEqBridge (natCode m) (encode a) (encode b) (natCode_correct m) (decode_encode a) (decode_encode b)
    apply Decidable.byContradiction
    intro no
    exact H (fun p _ => no ((stableIffBridge e e (stableModEq _ _ _) (stableModEq _ _ _)).mp p))
  | negSucc m =>
    have H := Replay_{id}.exportedNegative (m+1) (encode a).pos (encode a).neg (encode b).pos (encode b).neg
    let e := modEqBridge (natCode (m+1)) (encode a) (encode b) (natCode_correct _) (decode_encode a) (decode_encode b)
    let f := modEqBridge (rawNeg (natCode (m+1))) (encode a) (encode b) (Peanis.Analysis.Difference.neg m) (decode_encode a) (decode_encode b)
    apply Decidable.byContradiction
    intro no
    exact H (fun _ p => no ((stableIffBridge e f (stableModEq _ _ _) (stableModEq _ _ _)).mp p))'''
 (out/'tasks'/(id+'.json')).write_text(json.dumps(['pa',g,'?'],separators=(',',':'))+'\n')
 (out/'proofs'/(id+'.json')).write_text(json.dumps(['pa',g,p],separators=(',',':'))+'\n')
 rows.append(dict(source=name,id=id,alias=alias,theorem=th,normalizedType=normalized if normal else None))
(out/'proposals.json').write_text(json.dumps(rows,indent=2)+'\n')
print(len(rows),'source proposals',len({r['id'] for r in rows}),'pins')
