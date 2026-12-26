import './aggregation-support.mjs'
import {pin,raw,NoPrime,Support,CB,factorGraphFor} from './aggregation-support.mjs'
import {factorization as Fac} from '../choose-carry-count/factorization-helpers.mjs'
import {ordinaryR,ordinaryGraph,factorSteps,factorStep,once,readTrace,stepAt} from './aggregation-total.mjs'
import {vars,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,gen,gens,intro,intros,unpack,obtain,obtainAll,via,sym,rw,lemma,apply,use,have,invoke,spec,induct,request,refs,mp,both,left,right,cases,absurd,congr,witness,witnesses,pack,entries,lower} from '../../tools/calculus.mjs'
import {entry as E,prime as Pr,divides as dvd} from '../../tools/sequence.mjs'
import {power as P,choose as C,quotient as Q,odd as O,sqrt as S} from '../../tools/graphs.mjs'
import {refl,zero,fromEq,trans,plus,times,timesLt,convert,change,ltLe,weaken,posSucc,notLt,notLe,strict,unsucc,eqLE,conflict,leLt,posMul,succLe} from '../../tools/order.mjs'
import {readPower,samePower} from '../../tools/recursion.mjs'
import {zeroPower,setPower,stepPower,monoPow,onePower} from '../../tools/power.mjs'
import {readEntry,sameEntry} from '../../tools/entry.mjs'
import {nonzero,bound} from '../../tools/prime.mjs'
import {choosePos} from '../../tools/choose.mjs'
import {prover,saveResult} from '../../tools/prover.mjs'
import {here} from '../../tools/environment.mjs'
const [n,p,q,e,x,y,z,l,i,j,a,b,c,d,t,k,u,v,w,r,h,X,Y,W,oldC,oldM,ex,po]=vars('num prime quot exp coeff val end length idx j A B C D tmp k U V W root H xx yy ww oldCoeff oldPrime expFactor powFactor')
const twoN=mul(2,n)
const powBound=(p,n,k)=>{const [x,e,w]=vars('x e w');return every([x,e,w],impl(C(n,k,x),Fac(x,p,e),P(p,e,w),le(w,n)))}
pin('scope_choose_pow_factorization_le',[p,n,k],[lt(0,n)],powBound(p,n,k))
const leOne=(p,n,k)=>{const [x,e]=vars('x e');return every([x,e],impl(C(n,k,x),Fac(x,p,e),le(e,1)))}
const biggerSquare=(p,n)=>{const [w]=vars('largePower');return all(w,imp(P(p,2,w),lt(n,w)))}
pin('scope_choose_factorization_le_one_exact',[p,n,k],[biggerSquare(p,n)],leOne(p,n,k))
const coefficientGraph=(a,b,x,L)=>{const [i,y,e,p]=vars('i y e p');return every([i,y],impl(lt(i,L),E(a,b,i,y),exists([e,p],conj(Fac(x,i,e),P(i,e,p),E(a,b,s(i),mul(y,p))))))}
const powerOne=(p,ex,po,pr)=>{const [e]=vars('factorExponent');return zeroPower(p,po,setPower(p,ex,0,po,invoke([e],[Fac(x,p,e)],eq(e,0),[ex],[],apply('scope_factorization_nonprime',[x,p],[pr]))))}
const pos2n=trans(1,n,twoN,'hyp',witness(n,'ring')) // assume 0<n for checks below instead use actual mul_pos
const twoNpos=posMul(2,n,posSucc(1),'hyp')

const factorUpper=invoke([u,v,w],[CB(n,u),Fac(u,p,v),P(p,v,w)],le(w,twoN),[x,e,y],[],apply('scope_choose_pow_factorization_le',[p,twoN,n],[twoNpos]))
lemma('scope_bertrand_factor_le_total',[n,p,x,e,y],[lt(0,n),CB(n,x),Fac(x,p,e),P(p,e,y)],le(y,twoN),factorUpper)
const smallPow=witness(0,'rfl')
const squareOn=gen(w,intro(change(t=>lt(twoN,t),mul(p,p),w,sym(samePower(p,2,w,mul(p,p),'hyp',stepPower(p,1,p,onePower(p)))),trans(s(twoN),mul(s(r),s(r)),mul(p,p),apply('sqrt_upper',[twoN,r]),times(s(r),p,s(r),p,'hyp','hyp')))))
const eLe=invoke([u,v],[CB(n,u),Fac(u,p,v)],le(v,1),[x,e],[],apply('scope_choose_factorization_le_one_exact',[p,twoN,n],[squareOn]))
const factorPrime=monoPow(p,e,1,y,p,posSucc(0),eLe,'hyp',onePower(p))
lemma('scope_bertrand_large_prime_power_bound',[n,r,p,x,e,y],[S(twoN,r),lt(r,p),CB(n,x),Fac(x,p,e),P(p,e,y),Pr(p)],le(y,p),monoPow(p,e,1,y,p,weaken(1,p,bound(p)),eLe,'hyp',onePower(p)))
// The ordinary primorial step is monotone.
const yes=mp(Pr(s(i)),left(imp(neg(Pr(s(i))),eq(Y,oldM)), 'hyp'))
const no=mp(neg(Pr(s(i))),right(imp(Pr(s(i)),eq(Y,mul(oldM,s(i)))),'hyp'))
const yesLe=convert(oldM,Y,mul(oldM,1),mul(oldM,s(i)),times(oldM,oldM,1,s(i),refl(oldM),posSucc(i)),'ring',sym(yes))
lemma('scope_bertrand_primorial_step_mono',[i,oldM,Y],[ordinaryR(i,oldM,Y)],le(oldM,Y),cases(le(oldM,Y),Pr(s(i)),yesLe,fromEq(oldM,Y,sym(no))))
const localFactor=(L,i,val)=>{const [j,x]=vars('j x');return invoke([j,x],[lt(j,L),E(a,b,j,x)],factorStepFor(x0,a,b,j,x),[i,val])}
const factorStepFor=(coeff,A,B,i,x)=>{const [e,p]=vars('e p');return exists([e,p],conj(Fac(coeff,i,e),P(i,e,p),E(A,B,s(i),mul(x,p))))}
const factorStepsFor=(coeff,A,B,L)=>{const [i,x]=vars('i x');return every([i,x],impl(lt(i,L),E(A,B,i,x),factorStepFor(coeff,A,B,i,x)))}
const x0=x, fg=factorStepsFor(x,a,b,s(q)), pg=once(ordinaryR,c,d,q)
const stepLocal=(i,val,proof='hyp')=>{const [j,v]=vars('j value');return invoke([j,v],[lt(j,s(q)),E(a,b,j,v)],factorStepFor(x,a,b,j,v),[i,val],[proof,'hyp'])}
const prop=i=>{const [X,Y,W]=vars('upperCoeff upperPrim upperPow');return every([X,Y],impl(le(i,q),E(a,b,s(i),X),E(c,d,i,Y),and(all(W,imp(P(twoN,i,W),le(X,mul(W,Y)))),imp(le(r,i),le(X,mul(h,Y))))))}
const initialX=sameEntry(a,b,1,X,mul(1,po))
const initialY=sameEntry(c,d,0,Y,1)
const zeroPo=powerOne(0,ex,po,use('nat_not_prime_zero'))
const xOne=via(mul(1,po),initialX,po,use('one_mul',po),zeroPo)
const baseRaw=(target,p1,p2)=>fromEq(X,target,via(1,xOne,mul(p1,1),sym(use('mul_one',p1)),congr(t,mul(p1,t),1,Y,sym(initialY))))
const basePow=gen(W,intro(baseRaw(mul(W,Y),W,zeroPower(twoN,W)))) // need use W=1 explicitly
const baseBound=(W,proof)=>fromEq(X,mul(W,Y),via(1,xOne,W,sym(proof),mul(W,1),sym(use('mul_one',W)),congr(t,mul(W,t),1,Y,sym(initialY))))
const baseHigh=intro(have(eq(r,0),eqLE(r,0,'hyp',zero(r)),baseBound(h,zeroPower(twoN,h,setPower(twoN,r,0,h,'hyp')))))
const base=gens([X,Y],intros(3,obtainAll([ex,po],conj(Fac(x,0,ex),P(0,ex,po),E(a,b,1,mul(1,po))),stepLocal(0,1,posSucc(q)),unpack([Fac(x,0,ex),P(0,ex,po),E(a,b,1,mul(1,po))],'hyp',both(gen(W,intro(baseBound(W,zeroPower(twoN,W)))),baseHigh)))))
const iBound=weaken(i,q) // from s(i)≤q
const getIH=invoke([u,v],[le(i,q),E(a,b,s(i),u),E(c,d,i,v)],and(all(W,imp(P(twoN,i,W),le(u,mul(W,v)))),imp(le(r,i),le(u,mul(h,v)))),[oldC,oldM],[iBound,'hyp','hyp'])
const indH=and(all(W,imp(P(twoN,i,W),le(oldC,mul(W,oldM)))),imp(le(r,i),le(oldC,mul(h,oldM))))
const ordinary=stepAt(ordinaryR,c,d,q,i,oldM,Y,['hyp','hyp','hyp'])
const xEq=sameEntry(a,b,s(s(i)),X,mul(oldC,po))
const factorBound=apply('scope_bertrand_factor_le_total',[n,s(i),x,ex,po])
const primeMon=apply('scope_bertrand_primorial_step_mono',[i,oldM,Y])
// A factor bound and a prefix bound multiply. Re-associate variables before computing constants.
const rearrange=(a,b,c,d)=>{const [x,y,z,w]=vars('rearrA rearrB rearrC rearrD');return use('scope_bertrand_rearrange',a,b,c,d)}
{const [a,b,c,d]=vars('a b c d');lemma('scope_bertrand_rearrange',[a,b,c,d],[],eq(mul(mul(a,b),mul(c,d)),mul(mul(a,c),mul(b,d))),'ring')}
const ihSmall=(u)=>invoke([w],[P(twoN,i,w)],le(oldC,mul(w,oldM)),[u],[],left(imp(le(r,i),le(oldC,mul(h,oldM)))))
const lowNext=(out)=>readPower(twoN,i,u,convert(X,mul(out,Y),mul(oldC,po),mul(out,Y),
 trans(mul(oldC,po),mul(mul(u,oldM),twoN),mul(out,Y),times(oldC,mul(u,oldM),po,twoN,ihSmall(u),factorBound),
 convert(mul(mul(u,oldM),twoN),mul(out,Y),mul(mul(u,twoN),oldM),mul(out,Y),times(mul(u,twoN),out,oldM,Y,fromEq(mul(u,twoN),out,samePower(twoN,s(i),mul(u,twoN),out,stepPower(twoN,i,u),'hyp')),primeMon))),xEq,'rfl'))
const low=gen(W,intro(lowNext(W)))
const ihHigh=mp(le(r,i),right(all(W,imp(P(twoN,i,W),le(oldC,mul(W,oldM))))))
const primeBound=apply('scope_bertrand_large_prime_power_bound',[n,r,s(i),x,ex,po],['hyp',leLt(r,i,s(i),'hyp',refl(s(i))),'hyp','hyp','hyp','hyp'])
const highPrime=convert(X,mul(h,Y),mul(oldC,po),mul(mul(h,oldM),s(i)),times(oldC,mul(h,oldM),po,s(i),ihHigh,primeBound),xEq,via(mul(h,mul(oldM,s(i))),'ring',congr(t,mul(h,t),mul(oldM,s(i)),Y,sym(yes))))
const highNonprime=convert(X,mul(h,Y),oldC,mul(h,oldM),ihHigh,via(mul(oldC,po),xEq,mul(oldC,1),congr(t,mul(oldC,t),po,1,powerOne(s(i),ex,po,'hyp')),use('mul_one',oldC)),congr(t,mul(h,t),oldM,Y,sym(no)))
const highByCases=cases(le(X,mul(h,Y)),Pr(s(i)),highPrime,highNonprime)
const boundary=have(eq(r,s(i)),eqLE(r,s(i),'hyp',notLe(i,r)),lowNext(h)) // needs P(twoN,s(i),h), equality substitution
const boundaryFixed=have(eq(r,s(i)),eqLE(r,s(i),'hyp',notLe(r,i)),have(P(twoN,s(i),h),setPower(twoN,r,s(i),h,'hyp'),lowNext(h)))
const high=intro(cases(le(X,mul(h,Y)),le(r,i),highByCases,boundaryFixed))
const advanced=gens([X,Y],intros(3,obtain(oldC,E(a,b,s(i),oldC),readEntry(a,b,s(i)),obtain(oldM,E(c,d,i,oldM),readEntry(c,d,i),have(indH,getIH,have(ordinaryR(i,oldM,Y),ordinary,obtainAll([ex,po],conj(Fac(x,s(i),ex),P(s(i),ex,po),E(a,b,s(s(i)),mul(oldC,po))),stepLocal(s(i),oldC,succLe(s(i),q)),unpack([Fac(x,s(i),ex),P(s(i),ex,po),E(a,b,s(s(i)),mul(oldC,po))],'hyp',both(low,high)))))))))
const terminal=invoke([u,v],[le(q,q),E(a,b,s(q),u),E(c,d,q,v)],and(all(W,imp(P(twoN,q,W),le(u,mul(W,v)))),imp(le(r,q),le(u,mul(h,v)))),[z,y],[refl(q),'hyp','hyp'],spec(i,prop(i),q,induct(i,base,advanced)))
const final=unpack([all(W,imp(P(twoN,q,W),le(z,mul(W,y)))),imp(le(r,q),le(z,mul(h,y)))],terminal,cases(le(z,mul(h,y)),le(r,q),mp(le(r,q),'hyp'),readPower(twoN,q,u,trans(z,mul(u,y),mul(h,y),invoke([W],[P(twoN,q,W)],le(z,mul(W,y)),[u]),times(u,h,y,y,monoPow(twoN,q,r,u,h,twoNpos,weaken(q,r,notLe(r,q)),'hyp','hyp'),refl(y))))))
lemma('scope_bertrand_product_vs_primorial',[n,r,q,x,h,a,b,z,c,d,y],[lt(0,n),S(twoN,r),CB(n,x),P(twoN,r,h),E(a,b,0,1),E(a,b,s(q),z),fg,E(c,d,0,1),E(c,d,q,y),pg],le(z,mul(h,y)),final)
if(!process.env.BERTRAND_PRODUCT_LIB){
const id=process.argv[2]??'scope_bertrand_product_vs_primorial',req=request(id),task=[req[0],req[1],'?'];if(process.env.DUMP_DIR){const fs=await import('node:fs');fs.mkdirSync(process.env.DUMP_DIR,{recursive:true});fs.writeFileSync(process.env.DUMP_DIR+'/task.json', JSON.stringify(task)+'\n');fs.writeFileSync(process.env.DUMP_DIR+'/proof.json', JSON.stringify(req)+'\n');process.exit(0)}if(process.env.BUILD_ONLY){console.log(id,JSON.stringify(task).length,JSON.stringify(req).length);process.exit(0)}const worker=prover([])
try{if(process.env.TRIAL_ONLY){const r=await worker.trials(task,[req[2]]);console.log(JSON.stringify(r.results?.[0]?.issues?.slice(0,8)),r.ok)}else{const r=await worker.verify(task,req);console.log(r.ok,r.kernel,JSON.stringify(r.trial?.issues?.slice(0,2)));if(r.ok&&r.kernel)saveResult(r,here('.work/bertrand-actual/graph-'+id))}}finally{await worker.close()}
}
