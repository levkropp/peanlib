import '../../tools/proofs.mjs'
import fs from 'node:fs'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,unpack,obtain,obtainAll,via,sym,rw,lemma,apply,use,have,invoke,spec,induct,request,mp,both,left,right,cases,absurd,congr,witness,witnesses,pack,entries} from '../../tools/calculus.mjs'
import {prime as Pr,divides as dvd,either} from '../../tools/sequence.mjs'
import {quotient as Q,remainder as R,modEq as M,even as Ev,power as Pow} from '../../tools/graphs.mjs'
import {refl,zero,fromEq,trans,plus,times,timesLt,cancel,convert,change,ltLe,weaken,posSucc,notLt,notLe,strict,unsucc,eqLE,conflict,leLt,succLe,ne,posMul,posPred,plusLt} from '../../tools/order.mjs'
import {forward,reverse,iff,addRightCan,dvdLE} from '../../tools/divisibility.mjs'
import {readQ,readR,identity,remBound} from '../../tools/mod-order.mjs'
import {evenDvd} from '../../tools/even.mjs'
import {count} from '../../tools/count-graph.mjs'
import {readPower} from '../../tools/recursion.mjs'
process.env.QR_NEG_TWO_COUNT_LIB='1';process.env.EULER_SIGMA_LIB='1';process.env.QR_TERMINAL_LIB='1'
const {finish}=await import('../euclid-euler/sigma-traces.mjs')
await import('./neg-two-high-count.mjs')
const [p,l,t,k,u,r,j,z,w,b,i,h0,h1,h2,h3,h4,h5]=vars('p half threshold count u r j powA powB b i h0 h1 h2 h3 h4 h5')
const H=i=>{const [h]=vars('residue');return exists([h],and(R(mul(b,s(i)),p,h),lt(l,h)))}
const C=(l,n,k)=>count(H,n,k)
const Or=either(R(p,8,1),R(p,8,3))
const shape=[eq(p,s(add(l,l))),eq(p,s(s(b))),R(l,4,r),Q(l,4,u)]
const twice=x=>mul(2,x)
const lEq=identity(l,4,u,r)
for(let j=0;j<4;j++){
 const T=add(twice(u),Math.floor(j/2)),K=T
 const lVal=add(mul(4,u),j),pVal=add(mul(8,u),2*j+1)
 const lExact=via(add(mul(4,u),r),sym(lEq),rw(r,j,'hyp','ring'))
 const pExact=via(s(add(l,l)),'hyp',rw(l,lVal,lExact,'ring'))
 const low=convert(twice(T),l,twice(T),lVal,witness(j%2),'ring',sym(lExact))
 const high=convert(l,s(twice(T)),lVal,s(twice(T)),witness(1-j%2),lExact)
 const countEq=apply('scope_qr_neg_two_count_exact',[p,b,l,T,k],['hyp','hyp',low,high,'hyp'])
 const kExact=countEq
 const rExact=apply('division_remainder',[p,8,u,2*j+1],[both(witness(7-(2*j+1)),sym(pExact))])
 const matchR=n=>apply('remainder_unique',[p,8,2*j+1,n],[rExact,'hyp'])
 const notR=n=>intro(mp(eq(2*j+1,n),j*2+1<n?ne(2*j+1,n,witness(n-(2*j+1)-1)):intro(mp(eq(n,2*j+1),ne(n,2*j+1,witness((2*j+1)-n-1)),sym())),matchR(n)))
 const even=j===0||j===1
 const evenK=even?witness(u,'ring'):intro(mp(dvd(2,K),use('nat_two_not_dvd_two_mul_add_one',u),evenDvd(K,'hyp')))
 const parity=even?rw(k,K,kExact,evenK):intro(mp(Ev(K),evenK,change(x=>Ev(x),k,K,kExact,'hyp')))
 const orProof=j===0?intro(absurd(mp(R(p,8,1),'hyp',rExact))):j===1?intro(rExact):intro(mp(R(p,8,3),notR(3),mp(neg(R(p,8,1)),'hyp',notR(1))))
 const goal=even?both(intro(orProof),intro(parity)):both(intro(absurd(mp(Ev(k),parity))),intro(absurd(mp(Or,orProof))))
 lemma('scope_qr_neg_two_mod8_case_'+j,[p,b,l,u,r,k],[...shape,C(l,l,k),eq(r,j)],iff(Ev(k),Or),goal)
}
const remLt=remBound(l,4,r,posSucc(3))
const rl=unsucc(r,3,remLt)
const ge=j=>j===0?zero(r):notLt(r,j,intro(mp(eq(r,j-1),'hyp',eqLE(r,j-1,unsucc(r,j-1,'hyp'),ge(j-1)))))
const last=eqLE(r,3,rl,ge(3))
const result=iff(Ev(k),Or)
const go=j=>apply('scope_qr_neg_two_mod8_case_'+j,[p,b,l,u,r,k])
const case3=have(eq(r,3),last,go(3))
const branches=cases(result,eq(r,0),go(0),cases(result,eq(r,1),go(1),cases(result,eq(r,2),go(2),case3)))
lemma('scope_qr_neg_two_count_parity',[p,b,l,k],[eq(p,s(add(l,l))),eq(p,s(s(b))),C(l,l,k)],result,readQ(l,4,u,readR(l,4,r,branches)))
function lift(f,ctx=[]){if(!Array.isArray(f))return f;const [op,...a]=f;if(op==='v')return ctx[a[0]];if(op==='all'||op==='ex'){const x=v('bound_'+ctx.length);return (op==='all'?all:ex)(x,lift(a[0],[x,...ctx]))}return [op,...a.map(x=>lift(x,ctx))]}
const raw=path=>JSON.parse(fs.readFileSync(new URL(path,import.meta.url),'utf8'))
const Gauss=lift(raw('graph-scope_qr_gauss_power_congruence/task.json')[1]),Euler=lift(raw('euler-prior-formula.json'))
const Sq=(p,a)=>{const [b]=vars('root');return exists([b],M(p,mul(b,b),a))}
const B=add(l,l)
const G=(p,a,l,z,k,w)=>[Pr(p),eq(p,s(add(l,l))),neg(dvd(p,a)),Pow(a,l,z),count(i=>{const [r]=vars('residue');return exists([r],and(R(mul(a,s(i)),p,r),lt(l,r)))},l,k),Pow(add(l,l),k,w)]
const E=(a,p,l,z)=>[Pr(p),neg(M(p,a,0)),Q(p,2,l),Pow(a,l,z)]
const Cap=lift(raw('euler-prior-formula.json')[2][1]),Beta=lift(raw('euler-prior-formula.json')[1]),Dichotomy=lift(raw('euler-prior-formula.json')[2][2])
const proofE=left(Dichotomy,right(Beta))
const gauss=invoke([h0,h1,h2,h3,h4,h5],G(h0,h1,h2,h3,h4,h5),M(h0,h3,h5),[p,b,l,z,k,w])
const bPos=intro(mp(eq(p,2),'hyp',via(s(s(b)),'hyp',rw(b,0,'hyp','ring'))))
const bLt=convert(s(b),p,s(b),s(s(b)),use('le_succ',s(b)),'ring',sym())
const nodvd=intro(conflict(b,p,bLt,dvdLE(p,b,'hyp',bPos)))
const crit=invoke([h0,h1,h2,h3],E(h0,h1,h2,h3),iff(Sq(h1,h0),M(h1,h3,1)),[b,p,l,z],['hyp',intro(mp(dvd(p,b),'hyp',apply('mod_eq_zero_dvd',[p,b]))),'hyp','hyp'],proofE)
const sign=apply('scope_qr_sign_square_iff',[p,b,B,k,z,w],['hyp','hyp','hyp','hyp',gauss,crit])
const parity=apply('scope_qr_neg_two_count_parity',[p,b,l,k])
const final=both(intro(forward(Ev(k),Or,parity,forward(Sq(p,b),Ev(k),sign))),intro(reverse(Sq(p,b),Ev(k),sign,reverse(Ev(k),Or,parity))))
lemma('scope_qr_neg_two_supplement',[p,b],[Gauss,Euler,Pr(p),neg(eq(p,2)),eq(p,s(s(b)))],iff(Sq(p,b),Or),have(neg(dvd(p,b)),nodvd,readQ(p,2,l,have(eq(p,s(B)),apply('scope_qr_odd_prime_half',[p,l]),obtain(k,C(l,l,k),use('scope_qr_neg_two_count_total',p,b,l,l),readPower(b,l,z,readPower(B,k,w,final)))))))
lemma('scope_qr_neg_two_bundle',[],[Gauss,Euler],every([p,b],impl(Pr(p),neg(eq(p,2)),eq(p,s(s(b))),iff(Sq(p,b),Or))),gens([p,b],intros(3,apply('scope_qr_neg_two_supplement',[p,b]))))
await finish(process.argv[2]??'scope_qr_neg_two_bundle','.work/quadratic-reciprocity')
