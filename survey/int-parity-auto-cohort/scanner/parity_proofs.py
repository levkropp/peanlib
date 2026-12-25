from pathlib import Path
import json,sys,hashlib
sys.path.insert(0,'peanlib-public/survey/signed-rational')
sys.path.insert(0,'modeq-next')
from signed_tasks import *
import mod_solver as M
def s(x):return ['s',x]
def lt(a,b):return ['lt',a,b]
def bycases(A,G,P,Q):return by_cases(A,G,P,Q)
a,b,k,t,u,v,p,n,r,q=(V(x) for x in ['a','b','k','t','u','v','p','n','r','q'])
# 2a+1 != 2b: compare a and b using natural order and extract the gap.
doubleA=add(mul(2,a),1);doubleB=mul(2,b);N=neg(eq(doubleA,doubleB))
P=le(b,a);Q=le(a,b)
# b≤a implies 2b < 2a+1 with explicit gap 2k.
E1=eq(add(b,k),a)
ineq1=lt(doubleB,doubleA)
pr1=witness(mul(2,k),rw(a,add(b,k),symm('hyp'),'ring'))
C1=intro(mp(eq(doubleB,doubleA),mp(ineq1,use('lt_ne',doubleB,doubleA),'hyp'),symm('hyp')))
branch1=obtain(k,E1,'hyp',have(ineq1,pr1,C1))
# Otherwise a≤b and the gap cannot be zero; so b=a+succ t.
E2=eq(add(a,k),b)
notk=neg(eq(k,0))
eqab=trans(add(a,k),rw(k,0,'hyp','ring'),'hyp')
# if a=b, then b≤a, impossible in this branch
# obtain equality a=b then rewrite b to a in b≤a
noK=intro(have(eq(a,b),eqab,mp(P,'hyp',rw(b,a,symm('hyp'),use('le_refl',a)))))
E3=eq(k,s(t));ineq2=lt(doubleA,doubleB)
pr2=witness(mul(2,t),rw(b,add(a,k),symm('hyp'),rw(k,s(t),'hyp','ring')))
branch2=have(Q,mp(neg(P),use('le_of_not_le',b,a),'hyp'),obtain(k,E2,'hyp',have(notk,noK,obtain(t,E3,mp(notk,use('pred_exists',k),'hyp'),have(ineq2,pr2,mp(ineq2,use('lt_ne',doubleA,doubleB),'hyp'))))))
odd_f=alls([a,b],N);odd_p=gens([a,b],bycases(P,N,branch1,branch2))
# n(n+1) is even, with a constructive witness.
def pairEven(a):return ex(t,eq(mul(a,add(a,1)),mul(2,t)))
ev0=pairEven(0);EV=pairEven(a)
step=obtain(t,eq(mul(a,add(a,1)),mul(2,t)),'hyp',witness(add(t,add(a,1)),trans(add(mul(a,add(a,1)),mul(2,add(a,1))),'ring',rw(mul(a,add(a,1)),mul(2,t),'hyp','ring'))))
even_f=alln(a,EV);even_p=['induct',lower(witness(0,'ring')),lower(step,(a,))]
# 2 divides signed x(x+1). Raw code expression from existing general graph translator.
x=['var','Int',0];one=['const','Int',1];two=['const','Int',2]
mulE=['op','Int','mul',x,['op','Int','add',x,one]]
F=['dvd',two,mulE]
rawvs=[(p,n)]
e=M.equation(F,rawvs,(add(u,v),add(mul(p,n),n)))
evp=eq(mul(p,add(p,1)),mul(2,u));evn=eq(mul(n,add(n,1)),mul(2,v))
# use equality of natural polynomial differences as before
# direct ring witness with adjusted sum: left-equation minus right-equation = evp+evn
left,right=e[1:]
pr=M.eqproof(e,[evp,evn],[M.cn(1),M.cn(1)],{})
D=obtain(u,evp,use('nat_adjacent_even',p),obtain(v,evn,use('nat_adjacent_even',n),witness(add(u,v),witness(add(mul(p,n),n),pr))))
even_signed_f=alls([p,n],M.formula(F,rawvs));even_signed_p=['library',[['nat_adjacent_even',lower(even_f),lower(even_p)]],lower(gens([p,n],D))]
# Not 2 divides 2x+1, with arbitrary signed x raw code and arbitrary witness.
oddE=['op','Int','add',['op','Int','mul',two,x],one];F2=['dvd',two,oddE]
obs=M.equation(F2,rawvs,(u,v))
B1=add(p,v);B2=add(n,u);O=eq(add(mul(2,B1),1),mul(2,B2))
prO=M.eqproof(O,[obs],[M.cn(1)],{})
contr=mp(O,use('nat_double_odd_ne',B1,B2),prO)
odd_signed_f=alls([p,n],neg(M.formula(F2,rawvs)));odd_signed_p=['library',[['nat_double_odd_ne',lower(odd_f),lower(odd_p)]],lower(gens([p,n],intro(obtain(u,ex(v,obs),'hyp',obtain(v,obs,'hyp',contr)))))]
# If r<2 and r≠0 then r=1.
Er=eq(add(s(r),k),2);Et=eq(r,s(t))
H=eq(add(2,add(k,t)),add(2,0))
prH=trans(add(s(s(t)),k),'ring',trans(2,rw(s(t),r,symm('hyp'),'hyp'),'ring'))
zeroSum=mp(H,use('add_left_cancel',add(k,t),0,2),'hyp')
zeroT=mp(eq(add(k,t),0),use('sum_eq_zero',k,t),zeroSum)
prR=trans(s(t),'hyp',rw(t,0,zeroT,'ring'))
small_f=alln(r,imp(lt(r,2),imp(neg(eq(r,0)),eq(r,1))))
small_p=gen(r,intro(intro(obtain(k,Er,'hyp',obtain(t,Et,mp(neg(eq(r,0)),use('pred_exists',r),'hyp'),have(H,prH,prR))))))
# Numeral 1 has remainder 1 modulo 2: 2*q+r=1 implies q=0.
D1=eq(add(mul(2,q),r),1);G1=eq(r,1);Q0=eq(q,0)
case0=trans(add(mul(2,q),r),rw(q,0,'hyp','ring'),'hyp')
# q=s t makes 2q+r≥2, hence 1<2q+r contradicts decomposition.
L1=lt(1,add(mul(2,q),r))
prL1=witness(add(mul(2,t),r),rw(q,s(t),'hyp','ring'))
case1=obtain(t,eq(q,s(t)),mp(neg(Q0),use('pred_exists',q),'hyp'),have(L1,prL1,absurd(mp(eq(1,add(mul(2,q),r)),mp(L1,use('lt_ne',1,add(mul(2,q),r)),'hyp'),symm('hyp')))))
one_f=alls([q,r],imp(D1,G1));one_p=gens([q,r],intro(bycases(Q0,G1,case0,case1)))
out=Path('parity-next/auto');out.mkdir(exist_ok=True);(out/'tasks').mkdir(exist_ok=True);(out/'proofs').mkdir(exist_ok=True)
tasks=[
 ('Int.two_dvd_mul_add_one',lower(even_signed_f),even_signed_p,'even_signed'),
 ('Int.two_not_dvd_two_mul_add_one',lower(odd_signed_f),odd_signed_p,'odd_signed'),
 ('Int.emod_two_eq_zero_or_one',lower(small_f),lower(small_p),'small_rem'),
 ('Int.one_emod_two',lower(one_f),lower(one_p),'one_rem')]
rows=[]
for name,F,pr,code in tasks:
 id='parity_auto_'+hashlib.sha256(json.dumps(F,separators=(',',':')).encode()).hexdigest()[:16]
 alias='parity_auto_'+name.replace('.','_').lower()
 (out/'tasks'/(id+'.json')).write_text(json.dumps(['pa',F,'?'],separators=(',',':'))+'\n')
 (out/'proofs'/(id+'.json')).write_text(json.dumps(['pa',F,pr],separators=(',',':'))+'\n')
 if code=='even_signed':
  theorem=f"""theorem {alias} (x:Int) : (2:Int) ∣ x*(x+1) := by
  exact (dvdBridge (natCode 2) (rawMul (encode x) (rawAdd (encode x) (natCode 1))) (natCode_correct 2)
    (mul_correct _ _ (decode_encode x) (add_correct _ _ (decode_encode x) (natCode_correct 1)))).mp
    (Replay_{id}.exportedNegative (encode x).pos (encode x).neg)"""
 elif code=='odd_signed':
  theorem=f"""theorem {alias} (x:Int) : ¬ ((2:Int) ∣ 2*x+1) := by
  exact (not_congr (dvdBridge (natCode 2) (rawAdd (rawMul (natCode 2) (encode x)) (natCode 1)) (natCode_correct 2)
    (add_correct _ _ (mul_correct _ _ (natCode_correct 2) (decode_encode x)) (natCode_correct 1)))).mp
    (Replay_{id}.exportedNegative (encode x).pos (encode x).neg)"""
 elif code=='small_rem':
  theorem=f"""theorem {alias} (x:Int) : x%2=0 ∨ x%2=1 := by
  obtain ⟨r,e,hr,_⟩ := remRep x 2 (Nat.succ_pos 1)
  by_cases h:r=0
  · exact Or.inl (e.trans (congrArg Int.ofNat h))
  · exact Or.inr (e.trans (congrArg Int.ofNat (Replay_{id}.exportedNegative r ((negLeIff r.succ 2).mpr hr) h)))"""
 else:
  theorem=f"""theorem {alias} : (1:Int)%2=1 := by
  exact congrArg Int.ofNat (Replay_{id}.exportedNegative (1/2:Nat) (1%2:Nat) (Peanlib.Compare.splitNat (Nat.succ_pos 1) 1))"""
 rows.append(dict(source=name,id=id,alias=alias,code=code,theorem=theorem))
(out/'proposals.json').write_text(json.dumps(rows,indent=2)+'\n')
