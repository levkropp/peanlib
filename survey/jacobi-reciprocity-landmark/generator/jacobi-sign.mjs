import '../../tools/proofs.mjs'
import fs from 'node:fs'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,unpack,obtain,obtainAll,via,sym,rw,lemma,apply,use,have,invoke,spec,induct,request,mp,both,left,right,cases,absurd,congr,witness,witnesses,pack,entries} from '../../tools/calculus.mjs'
import {prime as Pr,divides as dvd,either} from '../../tools/sequence.mjs'
import {quotient as Q,remainder as R,modEq as M,even as Ev,power as Pow} from '../../tools/graphs.mjs'
import {refl,zero,fromEq,trans,plus,times,timesLt,cancel,convert,change,ltLe,weaken,posSucc,notLt,notLe,strict,unsucc,eqLE,conflict,leLt,succLe,ne,posMul,posPred,plusLt} from '../../tools/order.mjs'
import {forward,reverse,iff,addRightCan,dvdLE,pos} from '../../tools/divisibility.mjs'
import {readQ,readR,identity,remBound} from '../../tools/mod-order.mjs'
import {msym,mtrans,changeM,sameMod} from '../../tools/modular.mjs'
import {oneMod,toMod} from '../../tools/parity.mjs'
import {toParity,evenSum,sumEven} from '../../tools/even.mjs'
process.env.EULER_SIGMA_LIB='1';process.env.QR_TERMINAL_LIB='1';process.env.JACOBI_SQUARE_MUL_LIB='1'
const {finish}=await import('../euclid-euler/sigma-traces.mjs')
await import('./jacobi-square-multiplicativity.mjs')
const [p,q,a,b,c,x,y,z,l,m,n,u,v0,h0,h1,h2,X,Y,Z]=vars('p q a b c x y z l m n u v h0 h1 h2 X Y Z')
function lift(f,ctx=[]){if(!Array.isArray(f))return f;const [op,...a]=f;if(op==='v')return ctx[a[0]];if(op==='all'||op==='ex'){const x=v('bound_'+ctx.length);return (op==='all'?all:ex)(x,lift(a[0],[x,...ctx]))}return [op,...a.map(x=>lift(x,ctx))]}
const Euler=lift(JSON.parse(fs.readFileSync(new URL('euler-prior-formula.json',import.meta.url),'utf8')))
const QR=lift(JSON.parse(fs.readFileSync(new URL('qr-formal-release/survey/quadratic-reciprocity-landmark/evidence/full-target.json',import.meta.url),'utf8')))
export const Sq=(p,a)=>{const [b]=vars('root');return exists([b],M(p,mul(b,b),a))}
export const L=(p,a,z)=>and(imp(dvd(p,a),eq(z,0)),imp(neg(dvd(p,a)),and(imp(Sq(p,a),eq(z,1)),imp(neg(Sq(p,a)),eq(z,2)))))
export const P=(n,z)=>and(imp(Ev(n),eq(z,1)),imp(neg(Ev(n)),eq(z,2)))
export const E=(a,b,z)=>{const [l,m]=vars('halfA halfB');return exists([l,m],conj(Q(a,2,l),Q(b,2,m),P(mul(l,m),z)))}
const lvalue=(p,a,z,k,h='hyp')=>{
 const other=imp(neg(dvd(p,a)),and(imp(Sq(p,a),eq(z,1)),imp(neg(Sq(p,a)),eq(z,2))))
 if(k===0)return mp(dvd(p,a),left(other,h))
 const pairVal=mp(neg(dvd(p,a)),right(imp(dvd(p,a),eq(z,0)),h))
 return k===1?mp(Sq(p,a),left(imp(neg(Sq(p,a)),eq(z,2)),pairVal)):mp(neg(Sq(p,a)),right(imp(Sq(p,a),eq(z,1)),pairVal))
}
const pvalue=(n,z,k,h='hyp')=>k===1?mp(Ev(n),left(imp(neg(Ev(n)),eq(z,2)),h)):mp(neg(Ev(n)),right(imp(Ev(n),eq(z,1)),h))
const ltotal=k=>{
 const bad0=intro(absurd(mp(dvd(p,a),'hyp','hyp')))
 const good0=intro('rfl')
 const bad1=intro(absurd(mp(Sq(p,a),'hyp','hyp')))
 const bad2=intro(absurd(mp(Sq(p,a),'hyp','hyp')))
 if(k===0)return witness(0,both(good0,intro(absurd(mp(dvd(p,a),'hyp')))))
 if(k===1)return witness(1,both(bad0,intro(both(intro('rfl'),bad2))))
 return witness(2,both(bad0,intro(both(bad1,intro('rfl')))))
}
const existsL=ex(z,L(p,a,z))
lemma('scope_jacobi_l_total',[p,a],[],existsL,cases(existsL,dvd(p,a),ltotal(0),cases(existsL,Sq(p,a),ltotal(1),ltotal(2))))
const lu=k=>via(k,lvalue(p,a,x,k),sym(lvalue(p,a,y,k)))
lemma('scope_jacobi_l_unique',[p,a,x,y],[L(p,a,x),L(p,a,y)],eq(x,y),cases(eq(x,y),dvd(p,a),lu(0),cases(eq(x,y),Sq(p,a),lu(1),lu(2))))
lemma('scope_jacobi_l_one',[p,x],[Pr(p),L(p,1,x)],eq(x,1),
 have(neg(dvd(p,1)),apply('nat_prime_not_dvd_one',[p]),have(Sq(p,1),witness(1,witnesses([0,0],'ring')),lvalue(p,1,x,1))))
const mEq=(z,x,y,k,A,B,pz,px,py)=>rw(z,k,pz,rw(x,A,px,rw(y,B,py,
 witnesses(A*B===k?[0,0]:A*B>k?[(A*B-k)/3,0]:[0,(k-A*B)/3],'ring'))))
const goal=M(3,z,mul(x,y))
const prod=mul(a,b)
const divProd=side=>reverse(dvd(p,prod),either(dvd(p,a),dvd(p,b)),apply('nat_prime_dvd_mul',[p,a,b]),side==='a'?intro(absurd(mp(dvd(p,a),'hyp'))):intro('hyp'))
const aZero=have(dvd(p,prod),divProd('a'),rw(z,0,lvalue(p,prod,z,0),rw(x,0,lvalue(p,a,x,0),witnesses([0,0],'ring'))))
const bZero=have(dvd(p,prod),divProd('b'),rw(z,0,lvalue(p,prod,z,0),rw(y,0,lvalue(p,b,y,0),witnesses([0,0],'ring'))))
const parity=apply('scope_jacobi_prime_square_mul',[p,a,b])
const branch=(A,B)=>{
 const eqv= A===B?(A?both(intro('hyp'),intro('hyp')):both(intro(absurd(mp(Sq(p,a),'hyp'))),intro(absurd(mp(Sq(p,b),'hyp'))))):intro(A?mp(Sq(p,b),'hyp',forward(Sq(p,a),Sq(p,b))):mp(Sq(p,a),'hyp',reverse(Sq(p,a),Sq(p,b))))
 const sq=A===B?reverse(Sq(p,prod),iff(Sq(p,a),Sq(p,b)),parity,eqv):intro(mp(iff(Sq(p,a),Sq(p,b)),eqv,forward(Sq(p,prod),iff(Sq(p,a),Sq(p,b)),parity)))
 const k=A===B?1:2,sa=A?1:2,sb=B?1:2
 return have(A===B?Sq(p,prod):neg(Sq(p,prod)),sq,mEq(z,x,y,k,sa,sb,lvalue(p,prod,z,k),lvalue(p,a,x,sa),lvalue(p,b,y,sb)))
}
const nonzero=have(neg(dvd(p,prod)),apply('nat_prime_not_dvd_mul',[p,a,b]),cases(goal,Sq(p,a),cases(goal,Sq(p,b),branch(true,true),branch(true,false)),cases(goal,Sq(p,b),branch(false,true),branch(false,false))))
lemma('scope_jacobi_l_mul',[p,a,b,x,y,z],[Euler,Pr(p),neg(eq(p,2)),L(p,a,x),L(p,b,y),L(p,prod,z)],goal,cases(goal,dvd(p,a),aZero,cases(goal,dvd(p,b),bZero,nonzero)))
const pTotal=ex(z,P(n,z))
lemma('scope_jacobi_p_total',[n],[],pTotal,cases(pTotal,Ev(n),witness(1,both(intro('rfl'),intro(absurd(mp(Ev(n),'hyp'))))),witness(2,both(intro(absurd(mp(Ev(n),'hyp'))),intro('rfl')))))
const pUniq=k=>via(k,pvalue(n,x,k),sym(pvalue(n,y,k)))
lemma('scope_jacobi_p_unique',[n,x,y],[P(n,x),P(n,y)],eq(x,y),cases(eq(x,y),Ev(n),pUniq(1),pUniq(2)))
lemma('scope_jacobi_e_total',[a,b],[],ex(z,E(a,b,z)),readQ(a,2,l,readQ(b,2,m,obtain(z,P(mul(l,m),z),use('scope_jacobi_p_total',mul(l,m)),witness(z,witnesses([l,m],pack('hyp','hyp','hyp')))))))
const eParts=(a,b,l,m,z)=>[Q(a,2,l),Q(b,2,m),P(mul(l,m),z)]
const unpackE=(a,b,l,m,z,body)=>obtainAll([l,m],conj(...eParts(a,b,l,m,z)),'hyp',unpack(eParts(a,b,l,m,z),'hyp',body))
const eqa=apply('quotient_unique',[a,2,l,u]),eqb=apply('quotient_unique',[b,2,m,v0])
lemma('scope_jacobi_e_unique',[a,b,x,y],[E(a,b,x),E(a,b,y)],eq(x,y),
 unpackE(a,b,l,m,x,unpackE(a,b,u,v0,y,have(P(mul(l,m),y),change(t=>P(mul(t,m),y),u,l,sym(eqa),change(t=>P(mul(u,t),y),v0,m,sym(eqb),'hyp')),apply('scope_jacobi_p_unique',[mul(l,m),x,y])))))
// Exact PA sign for 1 has exponent 0.
const qOne=apply('division_quotient',[1,2,0,1],[both(witness(0),'ring')])
const eOne=unpackE(1,b,l,m,x,have(Ev(mul(l,m)),witness(0,rw(l,0,apply('quotient_unique',[1,2,l,0],['hyp',qOne]),'ring')),pvalue(mul(l,m),x,1)))
lemma('scope_jacobi_e_one_left',[b,x],[E(1,b,x)],eq(x,1),eOne)
const eComm=unpackE(a,b,l,m,x,witnesses([m,l],pack('hyp','hyp',change(t=>P(t,x),mul(l,m),mul(m,l),'ring','hyp'))))
lemma('scope_jacobi_e_comm',[a,b,x],[E(a,b,x)],E(b,a,x),eComm)
const [w]=vars('w')
const prodA=mul(a,b)
const eMulGoal=M(3,z,mul(x,y))
const bound=[oneMod(a),oneMod(b),E(a,c,x),E(b,c,y),E(prodA,c,z)]
const qEquality=invoke([h0,h1,h2],[Q(prodA,2,h0),Q(b,2,h1),Q(a,2,h2)],eq(h0,add(mul(a,h1),h2)),[v0,n,l],['hyp','hyp','hyp'],apply('nat_odd_mul_odd_div_two',[a,b]))
const cSame1=apply('quotient_unique',[c,2,u,m]),cSame2=apply('quotient_unique',[c,2,w,m])
const aCong=toMod(a,2,1)
const anCong=changeM(2,mul(a,n),n,mul(a,n),mul(1,n),apply('nat_mod_eq_mul',[2,a,1,n,n],[aCong,use('nat_mod_eq_refl',2,n)]))
const addCong=apply('nat_mod_eq_add',[2,mul(a,n),n,l,l],[anCong,use('nat_mod_eq_refl',2,l)])
const mulCong=apply('nat_mod_eq_mul',[2,add(mul(a,n),l),add(n,l),m,m],[addCong,use('nat_mod_eq_refl',2,m)])
const parCong=changeM(2,mul(v0,m),add(mul(l,m),mul(n,m)),mul(add(mul(a,n),l),m),mul(add(n,l),m),mulCong,rw(v0,add(mul(a,n),l),qEquality,'ring'),'ring')
const px=mul(l,m),py=mul(n,m),pz=mul(v0,m),xor=iff(Ev(px),Ev(py))
const par=toParity(pz,add(px,py),parCong)
const branchE=(A,B)=>{
 const same=A===B
 const h=same?(A?both(intro('hyp'),intro('hyp')):both(intro(absurd(mp(Ev(px),'hyp'))),intro(absurd(mp(Ev(py),'hyp'))))):intro(A?mp(Ev(py),'hyp',forward(Ev(px),Ev(py))):mp(Ev(px),'hyp',reverse(Ev(px),Ev(py))))
 const ev=same?reverse(Ev(pz),Ev(add(px,py)),par,sumEven(px,py,h)):intro(mp(xor,h,evenSum(px,py,forward(Ev(pz),Ev(add(px,py)),par))))
 const A1=A?1:2,B1=B?1:2,K=same?1:2
 return have(same?Ev(pz):neg(Ev(pz)),ev,mEq(z,x,y,K,A1,B1,pvalue(pz,z,K),pvalue(px,x,A1),pvalue(py,y,B1)))
}
const eb=cases(eMulGoal,Ev(px),cases(eMulGoal,Ev(py),branchE(true,true),branchE(true,false)),cases(eMulGoal,Ev(py),branchE(false,true),branchE(false,false)))
lemma('scope_jacobi_e_mul',[a,b,c,x,y,z],bound,eMulGoal,
 unpackE(a,c,l,m,x,unpackE(b,c,n,u,y,unpackE(prodA,c,v0,w,z,
 have(P(py,y),change(t=>P(mul(n,t),y),u,m,cSame1,'hyp'),have(P(pz,z),change(t=>P(mul(v0,t),z),w,m,cSame2,'hyp'),eb))))))
const sqPQ=Sq(p,q),sqQP=Sq(q,p)
const qrGoal=(p,q,l,m)=>conj(Q(p,2,l),Q(q,2,m),iff(Ev(mul(l,m)),iff(Sq(p,q),Sq(q,p))))
const cond=(p,q)=>[Pr(p),Pr(q),neg(eq(p,2)),neg(eq(q,2)),neg(eq(p,q))]
const qrCall=invoke([h0,h1],cond(h0,h1),exists([u,v0],qrGoal(h0,h1,u,v0)),[p,q])
const eqU=apply('quotient_unique',[p,2,u,l]),eqV=apply('quotient_unique',[q,2,v0,m])
const qrTest=iff(Ev(mul(l,m)),iff(sqPQ,sqQP))
const qrMove=change(t=>iff(Ev(mul(t,m)),iff(sqPQ,sqQP)),u,l,eqU,
 change(t=>iff(Ev(mul(u,t)),iff(sqPQ,sqQP)),v0,m,eqV,'hyp'))
const recGoal=M(3,x,mul(z,y))
const branchQR=(A,B)=>{
 // x = L(q,p): square QP B, y = L(p,q): square PQ A.
 const E1=A===B?1:2,X1=B?1:2,Y1=A?1:2
 const ev0=A===B?(A?both(intro('hyp'),intro('hyp')):both(intro(absurd(mp(sqPQ,'hyp'))),intro(absurd(mp(sqQP,'hyp'))))):intro(A?mp(sqQP,'hyp',forward(sqPQ,sqQP)):mp(sqPQ,'hyp',reverse(sqPQ,sqQP)))
 const ev=A===B?reverse(Ev(mul(l,m)),iff(sqPQ,sqQP),'hyp',ev0):intro(mp(iff(sqPQ,sqQP),ev0,forward(Ev(mul(l,m)),iff(sqPQ,sqQP),'hyp')))
 return have(A===B?Ev(mul(l,m)):neg(Ev(mul(l,m))),ev,mEq(x,z,y,X1,E1,Y1,lvalue(q,p,x,X1),pvalue(mul(l,m),z,E1),lvalue(p,q,y,Y1)))
}
const qrCases=cases(recGoal,sqPQ,cases(recGoal,sqQP,branchQR(true,true),branchQR(true,false)),cases(recGoal,sqQP,branchQR(false,true),branchQR(false,false)))
const diff=have(neg(dvd(p,q)),apply('scope_qr_other_prime_nodvd',[p,q]),have(neg(dvd(q,p)),apply('scope_qr_other_prime_nodvd',[q,p],['hyp','hyp',intro(mp(eq(p,q),'hyp',sym()))]),
 unpackE(p,q,l,m,z,obtainAll([u,v0],qrGoal(p,q,u,v0),qrCall,unpack([Q(p,2,u),Q(q,2,v0),iff(Ev(mul(u,v0)),iff(sqPQ,sqQP))],'hyp',have(qrTest,qrMove,qrCases))))))
const dpp=witness(1,'ring'),dqq=witness(1,'ring')
const same=have(dvd(p,q),change(t=>dvd(p,t),p,q,'hyp',dpp),have(dvd(q,p),change(t=>dvd(q,t),q,p,sym(),dqq),
 rw(x,0,lvalue(q,p,x,0),rw(y,0,lvalue(p,q,y,0),witnesses([0,0],'ring')))))
lemma('scope_jacobi_prime_reciprocity',[p,q,x,y,z],[QR,Pr(p),Pr(q),neg(eq(p,2)),neg(eq(q,2)),L(q,p,x),L(p,q,y),E(p,q,z)],recGoal,cases(recGoal,eq(p,q),same,diff))
if(!process.env.JACOBI_SIGN_LIB)await finish(process.argv[2]??'scope_jacobi_prime_reciprocity','.work/quadratic-reciprocity')
