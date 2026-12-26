import '../../tools/proofs.mjs'
import {vars,s,add,mul,eq,le,lt,neg,imp,and,all,intro,gen,both,lemma,request,apply,use,mp,v,witness,sym,via,rw,congr,obtain,witnesses,invoke,have,cases,gens,intros,every,impl,left,right} from '../../tools/calculus.mjs'
import {coprime as C,odd as O,descFactorial as D,remainder as R,sub,quotient as Q,even as E,modEq as M,power as P} from '../../tools/graphs.mjs'
import {divides as dvd,either,prime as Pr} from '../../tools/sequence.mjs'
import {iff,forward,reverse,pos,factor,addCan,addRightCan} from '../../tools/divisibility.mjs'
import {change,conflict,strict,refl,zero,times,fromEq,convert,trans,opposite} from '../../tools/order.mjs'
import {oneMod,remIs,readRem} from '../../tools/parity.mjs'
import {isOdd,oddNotEven,dvdEven,evenDvd} from '../../tools/even.mjs'
import {readR} from '../../tools/mod-order.mjs'
import {samePower} from '../../tools/recursion.mjs'
import {subEq,subZero} from '../../tools/truncated.mjs'
import {inc} from '../../tools/log-division.mjs'
import {json,here,line,sha} from '../../tools/environment.mjs'
import {prover,saveResult} from '../../tools/prover.mjs'
import {translation} from '../../survey/translate.mjs'
import {readFileSync} from 'node:fs'
import assert from 'node:assert/strict'
const [a,b,p,z]=vars('a b prime result')
const specs=[]
const addGoal=(name,xs,hs,goal,proof)=>{
 const id='v2_'+name.toLowerCase().replaceAll('.','_').replaceAll("'",'_prime')
 lemma(id,xs,hs,goal,proof);specs.push([name,id])
}
addGoal('Nat.Coprime.odd_of_left',[a],[C(2,a)],O(a),forward(C(2,a),O(a),use('nat_coprime_two_left',a)))
addGoal('Nat.Coprime.odd_of_right',[a],[C(a,2)],O(a),forward(C(a,2),O(a),use('nat_coprime_two_right',a)))
addGoal('Nat.Prime.dvd_or_dvd',[p,a,b],[Pr(p),dvd(p,mul(a,b))],either(dvd(p,a),dvd(p,b)),forward(dvd(p,mul(a,b)),either(dvd(p,a),dvd(p,b)),apply('nat_prime_dvd_mul',[p,a,b])))
addGoal('Nat.descFactorial_of_lt',[a,b],[lt(a,b)],all(z,imp(D(a,b,z),eq(z,0))),gen(z,intro(apply('desc_factorial_empty',[a,b,z]))))
const eqNext=eq(a,s(b)), less=le(a,b)
addGoal('Nat.of_le_succ',[a,b],[le(a,s(b))],either(less,eqNext),intro(['dne',intro(mp(less,'hyp',mp(neg(eqNext),forward(le(a,s(b)),either(eqNext,less),use('nat_le_succ_iff_eq_or_le',a,b)),'hyp')))]))
const x=eq(a,0),y=eq(a,1), L=le(2,a)
addGoal('Nat.two_le_iff',[a],[],iff(L,and(neg(x),neg(y))),both(
 intro(both(intro(conflict(0,2,witness(1),change(t=>le(2,t),a,0,'hyp','hyp'))),intro(conflict(1,2,witness(0),change(t=>le(2,t),a,1,'hyp','hyp'))))),
 intro(strict(1,a,pos(a,left(neg(y))),intro(mp(y,right(neg(x)),sym()))))))
const [q,r,m,u,w,g,h]=vars('quotient remainder modulus witness second graph graphB')
const DD=dvd(2,a)
addGoal('Nat.two_dvd_ne_zero',[a],[],iff(neg(DD),oneMod(a)),both(
 intro(isOdd(a,intro(mp(DD,'hyp',evenDvd(a))))),
 intro(intro(mp(E(a),oddNotEven(a),dvdEven(a))))))
const step=(a,x,y)=>apply('nat_mod_two_add_succ_mod_two',[a,x,y])
for(const [name,c,d] of [['Nat.succ_mod_two_eq_zero_iff',0,1],['Nat.succ_mod_two_eq_one_iff',1,0]]){
 const lhs=remIs(inc(a),2,c),rhs=remIs(a,2,d)
 const x= q,y=r
 const yEq=readRem(inc(a),2,c,y),xEq=readRem(a,2,d,x)
 const sum=step(a,x,y)
 const go=addRightCan(x,d,c,via(add(x,y),rw(c,y,sym(yEq)),1,sum,'ring'))
 const back=addCan(y,c,d,via(add(x,y),rw(d,x,sym(xEq)),1,sum,'ring'))
 addGoal(name,[a],[],iff(lhs,rhs),both(intro(gen(x,intro(readR(inc(a),2,y,go)))),intro(gen(y,intro(readR(a,2,x,back))))))
}
let odd=reverse(O(a),oneMod(a),use('nat_odd_iff',a))
const root=mul(2,q)
const H=invoke([g],[Q(a,2,g)],eq(inc(mul(2,g)),a),[q],['hyp'],apply('nat_two_mul_div_two_add_one_of_odd',[a],[odd]))
const hPos=fromEq(inc(root),a,H)
const l=trans(1,inc(root),a,witness(root,'ring'),hPos)
addGoal('Nat.two_mul_odd_div_two',[a],[oneMod(a)],every([q,r],impl(Q(a,2,q),sub(a,1,r),eq(root,r))),
 gens([q,r],intros(2,addCan(root,r,1,via(inc(root),'ring',a,H,sym(subEq(a,1,r,l)))))))
const even=mul(2,a), bit=inc(mul(2,u))
const e=via(mul(2,s(u)),congr(w,mul(2,w),a,s(u)), 'ring')
const lower=convert(1,even,1,mul(2,1),times(2,2,1,a,refl(2),'hyp'),'ring','ring')
const subproof=subEq(even,1,r,lower)
addGoal('Nat.two_not_dvd_two_mul_sub_one',[a],[lt(0,a)],all(r,imp(sub(even,1,r),neg(dvd(2,r)))),
 gen(r,intro(obtain(u,eq(a,s(u)),apply('rp_pos_pred',[a]),change(t=>neg(dvd(2,t)),bit,r,
   addCan(bit,r,1,via(mul(2,s(u)),'ring',even,congr(w,mul(2,w),s(u),a,sym()),sym(subproof))),
   use('nat_not_two_dvd_bit1',u))))))
const dgraph=all(r,imp(sub(b,a,r),dvd(m,r)))
addGoal("Nat.modEq_of_dvd'",[m,a,b],[le(a,b),dgraph],M(m,a,b),obtain(r,sub(b,a,r),use('sub_total',b,a),
 factor(m,r,u,witnesses([u,0],via(add(a,r),congr(w,add(a,w),mul(m,u),r),b,subEq(b,a,r),'ring')),
 invoke([g],[sub(b,a,g)],dvd(m,g),[r]))))
const square=(x)=>mul(x,x)
const [xx,yy,zz,rr]=vars('squareA squareB differenceAB differenceA')
const prod=mul(add(a,b),rr)
const aSq=samePower(a,2,xx,square(a),'hyp',use('power_at_two',a))
const bSq=samePower(b,2,yy,square(b),'hyp',use('power_at_two',b))
const eSub=subEq(a,b,rr)
const eSum=via(add(square(b),prod),congr(w,add(w,prod),yy,square(b),bSq),
 add(square(b),mul(add(add(b,rr),b),rr)),congr(w,add(square(b),mul(add(w,b),rr)),a,add(b,rr),sym(eSub)),
 square(add(b,rr)),'ring',square(a),congr(w,square(w),add(b,rr),a,eSub),sym(aSq))
const positiveSide=addCan(zz,prod,yy,via(xx,subEq(xx,yy,zz,witness(prod,eSum)),sym(eSum)))
const leAB=opposite(b,a)
const lessSquares=convert(xx,yy,square(a),square(b),times(a,b,a,b,leAB,leAB),aSq,sym(bSq))
const negativeSide=via(0,subZero(xx,yy,zz,lessSquares),mul(add(a,b),0),'ring',congr(w,mul(add(a,b),w),0,rr,sym(subZero(a,b,rr,leAB))))
addGoal('Nat.sq_sub_sq',[a,b],[],every([xx,yy,zz,rr],impl(P(a,2,xx),P(b,2,yy),sub(xx,yy,zz),sub(a,b,rr),eq(zz,prod))),
 gens([xx,yy,zz,rr],intros(4,cases(eq(zz,prod),le(b,a),positiveSide,negativeSide))))
const index=json('.work/latest-public-v2/targets.json')
const rows=['Data','Algebra'].flatMap(k=>{const data=readFileSync(here('.work/latest-public-v2/'+k+'.js'),'utf8');return JSON.parse('['+data.slice('globalThis.PeanlibIndex.add('.length,-2)+']')[1]})
const targets=new Map(rows.flatMap(([path,blob,imports,decls])=>decls.map(d=>[d[0],d])))
const worker=prover([])
let bad=0
try{
 for(const [name,id] of specs){
  if(process.argv.length>2&&!process.argv.slice(2).includes(name))continue
  const req=request(id), task=[req[0],req[1],'?']
  try{
   assert.deepEqual(task,translation(targets.get(name)[3]).task,'registered task mismatch')
   assert.equal(sha(line(task)),index.find(x=>x[0]===name)[1])
   const r=await worker.verify(task,req)
   if(!r.ok||!r.kernel){console.log(name,'FAILED',JSON.stringify(r.trial?.issues?.slice(0,1).map(e=>({path:e.path,reason:e.reason,claim:e.claim,goal:e.goal}))));bad++;continue}
   saveResult(r,here('.work/int-prime-reuse/v2-direct/'+id))
   console.log(name,'OK')
  }catch(e){console.log(name,'ERROR',e.message);bad++}
 }
}finally{await worker.close()}
process.exitCode=bad?1:0
