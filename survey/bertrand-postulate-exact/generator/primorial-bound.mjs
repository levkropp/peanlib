import './aggregation-support.mjs'
import {pin,raw,NoPrime,Support,CB,factorGraphFor} from './aggregation-support.mjs'
import {ordinaryR,ordinaryGraph,trace,once,readTrace,stepAt} from './aggregation-total.mjs'
import {vars,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,gen,gens,intro,intros,unpack,obtain,obtainAll,via,sym,rw,lemma as checkedLemma,apply,use,have,invoke,spec,induct,request,refs,mp,both,left,right,cases,absurd,congr,witness,witnesses,pack,entries,lower} from '../../tools/calculus.mjs'
import {entry as E,prime as Pr,divides as dvd} from '../../tools/sequence.mjs'
import {power as P,choose as C,quotient as Q,odd as O,sqrt as S} from '../../tools/graphs.mjs'
import {refl,zero,fromEq,trans,plus,times,timesLt,convert,change,ltLe,weaken,posSucc,notLt,notLe,strict,unsucc,eqLE,conflict,leLt,posMul,succLe} from '../../tools/order.mjs'
import {readEntry,sameEntry} from '../../tools/entry.mjs'
import {iff} from '../../tools/divisibility.mjs'
import {prover,saveResult} from '../../tools/prover.mjs'
import {here} from '../../tools/environment.mjs'
const lemma=(name,xs,hs,goal,body)=>{
 function visit(node,path){if(node===undefined){console.log(name,'undefined',path);throw Error('undefined')};if(Array.isArray(node))node.forEach((x,i)=>visit(x,[...path,i]));else if(node&&node.op)node.args.forEach((x,i)=>visit(x,[...path,node.op,i]))}
 visit(body,[]);return checkedLemma(name,xs,hs,goal,body)
}
const [a,b,c,d,L,M,i,j,k,x,y,z,X,Y,p,u,v,w,t,h,A,B,J]=vars('code stride suffixcode suffixstride L M i j k X Y Z newX newY p u v w t base upperA upperB J')
const shift=(m)=>(i,x,y)=>and(imp(Pr(s(add(m,i))),eq(y,mul(x,s(add(m,i))))),imp(neg(Pr(s(add(m,i)))),eq(y,x)))
const shiftSteps=once(shift(M),c,d,J)
const ordinarySteps=once(ordinaryR,a,b,L)
const prop=i=>{const [x,y]=vars('shiftX shiftY');return every([x,y],impl(le(i,J),E(a,b,add(M,i),x),E(c,d,i,y),eq(x,mul(h,y))))}
const baseX=sameEntry(a,b,add(M,0),X,h,'hyp',change(t=>E(a,b,t,h),M,add(M,0),sym(use('add_zero',M)),'hyp'))
const baseY=sameEntry(c,d,0,Y,1)
const base=gens([X,Y],intros(3,via(h,baseX,mul(h,1),sym(use('mul_one',h)),congr(t,mul(h,t),1,Y,sym(baseY)))))
const oldEq=invoke([u,v],[le(i,J),E(a,b,add(M,i),u),E(c,d,i,v)],eq(u,mul(h,v)),[x,y],[weaken(i,J),'hyp','hyp'])
const nextIndex=change(t=>E(a,b,t,X),add(M,s(i)),s(add(M,i)),'ring','hyp')
const idxBound=convert(s(add(M,i)),L,add(M,s(i)),L,trans(add(M,s(i)),add(M,J),L,plus(M,M,s(i),J,refl(M),'hyp'),'hyp'))
const oldStep=stepAt(ordinaryR,a,b,L,add(M,i),x,X,[idxBound,'hyp','hyp'])
const shiftStep=stepAt(shift(M),c,d,J,i,y,Y)
const oldYes=mp(Pr(s(add(M,i))),left(imp(neg(Pr(s(add(M,i)))),eq(X,x))))
const oldNo=mp(neg(Pr(s(add(M,i)))),right(imp(Pr(s(add(M,i))),eq(X,mul(x,s(add(M,i)))))))
const shiftYes=mp(Pr(s(add(M,i))),left(imp(neg(Pr(s(add(M,i)))),eq(Y,y))))
const shiftNo=mp(neg(Pr(s(add(M,i)))),right(imp(Pr(s(add(M,i))),eq(Y,mul(y,s(add(M,i)))))))
const stepTrue=via(mul(x,s(add(M,i))),oldYes,mul(mul(h,y),s(add(M,i))),congr(t,mul(t,s(add(M,i))),x,mul(h,y),oldEq),mul(h,mul(y,s(add(M,i)))),'ring',congr(t,mul(h,t),mul(y,s(add(M,i))),Y,sym(shiftYes)))
const stepFalse=via(x,oldNo,mul(h,y),oldEq,congr(t,mul(h,t),y,Y,sym(shiftNo)))
const adv=gens([X,Y],intros(3,obtain(x,E(a,b,add(M,i),x),readEntry(a,b,add(M,i)),obtain(y,E(c,d,i,y),readEntry(c,d,i),have(E(a,b,s(add(M,i)),X),nextIndex,have(ordinaryR(add(M,i),x,X),oldStep,have(shift(M)(i,y,Y),shiftStep,cases(eq(X,mul(h,Y)),Pr(s(add(M,i))),stepTrue,stepFalse))))))))
const end=invoke([u,v],[le(J,J),E(a,b,add(M,J),u),E(c,d,J,v)],eq(u,mul(h,v)),[A,B],[refl(J),'hyp','hyp'],spec(i,prop(i),J,induct(i,base,adv)))
lemma('scope_bertrand_primorial_shift_split',[a,b,L,M,J,h,A,c,d,B],[le(add(M,J),L),E(a,b,M,h),E(a,b,add(M,J),A),ordinarySteps,E(c,d,0,1),E(c,d,J,B),shiftSteps],eq(A,mul(h,B)),end)
const sf=x=>{const [p]=vars('sfPrime');return all(p,imp(Pr(p),neg(dvd(mul(p,p),x))))}
const membership=(x,L)=>{const [p]=vars('memberPrime');return all(p,imp(Pr(p),iff(dvd(p,x),le(p,L))))}
pin('scope_primorial_trace_pos',[a,b,L,x],[E(a,b,0,1),E(a,b,L,x),ordinarySteps],lt(0,x))
pin('scope_primorial_trace_sf',[a,b,L,x],[E(a,b,0,1),E(a,b,L,x),ordinarySteps],sf(x))
pin('scope_primorial_trace_prime',[a,b,L,x,p],[Pr(p),E(a,b,0,1),E(a,b,L,x),ordinarySteps],iff(dvd(p,x),le(p,L)))
pin('scope_primorial_odd_step',[i,x,y],[neg(eq(i,1)),O(i),ordinaryR(i,x,y)],eq(y,x))
pin('scope_primorial_choose_le',[i,j,Y,X,z,w],[le(j,i),lt(0,Y),sf(Y),eq(mul(X,z),Y),membership(Y,add(i,j)),membership(X,i),C(add(i,j),i,w),lt(0,X)],le(Y,mul(X,w)))
const prefix=(I)=>{const [j,x,y]=vars('prefixJ prefixX prefixY');return gens([j,x,y],intros(3,stepAt(ordinaryR,a,b,L,j,x,y,[ltLe(j,I,L),'hyp','hyp'])))}
const atPos=(I,X,leI)=>apply('scope_primorial_trace_pos',[a,b,I,X],['hyp','hyp',prefix(I)])
const atSf=(I,X)=>apply('scope_primorial_trace_sf',[a,b,I,X],['hyp','hyp',prefix(I)])
const atMem=(I,X)=>gen(p,intro(apply('scope_primorial_trace_prime',[a,b,I,X,p],['hyp','hyp','hyp',prefix(I)])))
const iLeL=trans(i,add(i,j),L,witness(j,'rfl'),'hyp')
const split=apply('scope_bertrand_primorial_shift_split',[a,b,L,i,j,X,Y,c,d,z])
const binProof=obtain(z,trace(shift(i),j,z),use('scope_bertrand_shift_prime_trace_total',i,j),readTrace(shift(i),j,z,c,d,apply('scope_primorial_choose_le',[i,j,Y,X,z,w],['hyp',atPos(add(i,j),Y),atSf(add(i,j),Y),sym(split),atMem(add(i,j),Y),have(le(i,L),iLeL,atMem(i,X)),'hyp',have(le(i,L),iLeL,atPos(i,X))])))
const binCond=every([i,j,X,Y,w],impl(le(add(i,j),L),le(j,i),E(a,b,i,X),E(a,b,add(i,j),Y),C(add(i,j),i,w),le(Y,mul(X,w))))
const binAll=gens([i,j,X,Y,w],intros(5,binProof))
const oddCond=every([j,X,Y],impl(lt(j,L),neg(eq(j,1)),O(j),E(a,b,j,X),E(a,b,s(j),Y),eq(Y,X)))
const oddAll=gens([j,X,Y],intros(5,apply('scope_primorial_odd_step',[j,X,Y],['hyp','hyp',stepAt(ordinaryR,a,b,L,j,X,Y)])))
const primePowerProp=i=>{const [X,Y]=vars('primorial p4');return impl(le(i,L),lt(0,i),every([X,Y],impl(E(a,b,i,X),P(4,i,Y),lt(X,Y))))}
pin('scope_primorial_power_strict',[a,b,L],[E(a,b,0,1),E(a,b,1,1),E(a,b,2,2),oddCond,binCond],all(i,primePowerProp(i)))
const oneLeL=trans(1,2,L,posSucc(1),'hyp')
const zeroLtL=oneLeL
const step01=stepAt(ordinaryR,a,b,L,0,1,x,[zeroLtL,'hyp','hyp'])
const oneEq=mp(neg(Pr(1)),right(imp(Pr(1),eq(x,mul(1,1))),step01),use('nat_not_prime_one'))
const eOne=obtain(x,E(a,b,1,x),readEntry(a,b,1),change(t=>E(a,b,1,t),x,1,oneEq,'hyp'))
const step12=stepAt(ordinaryR,a,b,L,1,1,x,['hyp','hyp','hyp'])
const twoEq=via(mul(1,2),mp(Pr(2),left(imp(neg(Pr(2)),eq(x,1)),step12),use('nat_prime_two')),use('one_mul',2))
const eTwo=obtain(x,E(a,b,2,x),readEntry(a,b,2),change(t=>E(a,b,2,t),x,2,twoEq,'hyp'))
const out=invoke([u,v],[E(a,b,L,u),P(4,L,v)],lt(u,v),[A,B],[],mp(lt(0,L),mp(le(L,L),spec(i,primePowerProp(i),L,apply('scope_primorial_power_strict',[a,b,L],['hyp','hyp','hyp',oddAll,binAll])),refl(L)),trans(1,2,L,posSucc(1),'hyp')))
const strictBound=have(E(a,b,1,1),eOne,have(E(a,b,2,2),eTwo,out))
lemma('scope_bertrand_primorial_upper',[a,b,L,A,B],[le(2,L),E(a,b,0,1),E(a,b,L,A),ordinarySteps,P(4,L,B)],le(A,B),weaken(A,B,strictBound))
if(!process.env.BERTRAND_PRIMORIAL_LIB){
const id=process.argv[2]??'scope_bertrand_primorial_upper',req=request(id),task=[req[0],req[1],'?'];if(process.env.DUMP_DIR){const fs=await import('node:fs');fs.mkdirSync(process.env.DUMP_DIR,{recursive:true});fs.writeFileSync(process.env.DUMP_DIR+'/task.json', JSON.stringify(task)+'\n');fs.writeFileSync(process.env.DUMP_DIR+'/proof.json', JSON.stringify(req)+'\n');process.exit(0)}if(process.env.BUILD_ONLY){console.log(id,JSON.stringify(task).length,JSON.stringify(req).length);process.exit(0)}const worker=prover([])
try{if(process.env.TRIAL_ONLY){const r=await worker.trials(task,[req[2]]);console.log(JSON.stringify(r.results?.[0]?.issues?.slice(0,8)),r.ok)}else{const r=await worker.verify(task,req);console.log(r.ok,r.kernel,JSON.stringify(r.trial?.issues?.slice(0,2)));if(r.ok&&r.kernel)saveResult(r,here('.work/bertrand-actual/graph-'+id))}}finally{await worker.close()}
}
