import json,pathlib,sys,hashlib,itertools
sys.path[:0]=['peanlib-public/survey/signed-rational','modeq-next','cancel-next','div-next','div-poly-next']
from signed_tasks import *
import mod_solver as M
from cancel_solver import solveC
from cancel_lemma import f as cf,pf as cpf
import div_poly_solver as DP
def E(op,a,b):return ['op','Int',op,a,b]
def X(i,n):return ['var','Int',n-1-i]
Z=['const','Int',0];n=4;a,b,c,q=(X(i,n) for i in range(4))
G=['eq','Int',c,E('mul',a,q)];A=['eq','Int',a,Z];Q=['eq','Int',q,Z];H=['dvd',E('mul',a,b),c];T=['dvd',b,q]
vs=[(V(f'p{i}'),V(f'n{i}')) for i in range(n)];vars=list(itertools.chain.from_iterable(vs));vals={f'x{i}':M.pminus(M.vv(p),M.vv(q)) for i,(p,q) in enumerate(vs)}
EG=M.equation(G,vs);EA=M.equation(A,vs);EQ=M.equation(Q,vs)
pre=((M.difference(G,n),EG),)
goal=['imp',H,T];GF=M.formula(goal,vs)
Ppos=have(EQ,mp(EA,'hyp','hyp'),solveC(goal,vs,vals,n,(*pre,(M.difference(Q,n),EQ))))
Pneg=solveC(goal,vs,vals,n,pre,((M.difference(A,n),EA),))
assert Pneg is not None
pr=intro(intro(by_cases(EA,GF,Ppos,Pneg)))
g=lower(alls(vars,imp(EG,imp(imp(EA,EQ),GF))));p=['library',[['signed_factor_cancel',lower(cf),lower(cpf)]],lower(gens(vars,pr))]
tasks=[('Int.dvd_div_of_mul_dvd',g,p,'product')]
q0=V('q');goal2=eq(add(0,add(q0,1)),add(add(q0,1),add(0,0)))
tasks.append(('Int.ediv_of_neg_of_pos',lower(alln(q0,goal2)),lower(gen(q0,'ring')),'ediv'))
out=pathlib.Path('div-final-next/auto');out.mkdir(exist_ok=True);(out/'tasks').mkdir(exist_ok=True);(out/'proofs').mkdir(exist_ok=True)
rows=[]
for name,F,proof,kind in tasks:
 id='divfinal_auto_'+hashlib.sha256(json.dumps(F,separators=(',',':')).encode()).hexdigest()[:16]
 alias='divfinal_auto_'+name.replace('.','_').lower()
 if kind=='product':
  theorem=f"""theorem {alias} (a b c:Int) : a*b ∣ c → b ∣ c/a := by
  intro hd
  have hgraph : c=a*(c/a) := edivExact a c (dvdMulLeftCF hd)
  have hz : a=0 → c/a=0 := by
    intro h; subst a; exact divZero c
  have g := (eqBridge (encode c) (rawMul (encode a) (encode (c/a))) (decode_encode c) (mul_correct _ _ (decode_encode a) (decode_encode (c/a)))).mpr hgraph
  have z := (congrImp (eqBridge (encode a) (natCode 0) (decode_encode a) (natCode_correct 0)) (eqBridge (encode (c/a)) (natCode 0) (decode_encode (c/a)) (natCode_correct 0))).mpr hz
  have h := (dvdBridge (rawMul (encode a) (encode b)) (encode c) (mul_correct _ _ (decode_encode a) (decode_encode b)) (decode_encode c)).mpr hd
  exact (dvdBridge (encode b) (encode (c/a)) (decode_encode b) (decode_encode (c/a))).mp
    (Replay_{id}.exportedNegative (encode a).pos (encode a).neg (encode b).pos (encode b).neg (encode c).pos (encode c).neg (encode (c/a)).pos (encode (c/a)).neg g z h)"""
 else:
  theorem=f"""theorem {alias} (a b:Int) : a<0 → 0<b → a/b = -((-a-1)/b+1) := by
  intro hn hp
  cases a with
  | ofNat a => exact False.elim (natCastNotNegative a hn)
  | negSucc a =>
    cases b with
    | negSucc b => exact False.elim (negSuccNotPositive b hp)
    | ofNat b =>
      cases b with
      | zero => exact False.elim (natCastNotNegative 0 hp)
      | succ b =>
        let q := a/(b+1)
        have hz : -Int.negSucc a - (1:Int) = (a:Int) := by
          change Int.subNatNat (a+1) 1 = Int.ofNat a
          have e := Int.subNatNat_of_sub_eq_zero (Peanlib.Compare.subZero (Nat.succ_le_succ (Nat.zero_le a)))
          exact e.trans (congrArg Int.ofNat (Nat.succ_sub_succ a 0))
        rw [hz]
        change Int.negSucc q = -((q:Int)+1)
        exact (eqBridge (rawNeg (natCode (q+1))) (rawNeg (rawAdd (natCode q) (natCode 1)))
          (Peanis.Analysis.Difference.neg q) (neg_correct _ (add_correct _ _ (natCode_correct q) (natCode_correct 1)))).mp
          (Replay_{id}.exportedNegative q)"""
 (out/'tasks'/(id+'.json')).write_text(json.dumps(['pa',F,'?'],separators=(',',':'))+'\n')
 (out/'proofs'/(id+'.json')).write_text(json.dumps(['pa',F,proof],separators=(',',':'))+'\n')
 rows.append(dict(source=name,id=id,alias=alias,theorem=theorem))
(out/'proposals.json').write_text(json.dumps(rows,indent=2)+'\n')
print(len(rows),'proposed')
