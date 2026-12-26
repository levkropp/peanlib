import '../choose-carry-count/kummer-graph-helpers.mjs'
import {factorization as Fac,readFactor} from '../choose-carry-count/factorization-helpers.mjs'
import {vars,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,gen,gens,intro,intros,unpack,obtain,obtainAll,via,sym,rw,lemma,apply,use,have,invoke,spec,induct,request,refs,mp,both,left,right,cases,absurd,congr,witness,witnesses,pack,entries,lower} from '../../tools/calculus.mjs'
import {entry as E,prime as Pr,divides as dvd} from '../../tools/sequence.mjs'
import {power as P,choose as Choose} from '../../tools/graphs.mjs'
import {readPower,samePower} from '../../tools/recursion.mjs'
import {readEntry,sameEntry} from '../../tools/entry.mjs'
import {appendCode,copyEntry} from '../../tools/append.mjs'
import {readBack} from '../../tools/tabulate.mjs'
import {refl,zero,fromEq,trans,plus,times,timesLt,convert,change,ltLe,weaken,posSucc,notLt,notLe,strict,unsucc,eqLE,conflict,leLt,succLe} from '../../tools/order.mjs'
import {prover,saveResult} from '../../tools/prover.mjs'
import {here} from '../../tools/environment.mjs'
const [a,b,c,d,l,i,j,x,y,z,n,k,e,p,h,t]=vars('code stride newCode newStride len idx j x y z num offset exp pow prev repl')
const initial=both(witness(0),witness(0))
const once=(R,A,B,L)=>{const [i,x,y]=vars('idx x y');return every([i,x,y],impl(lt(i,L),E(A,B,i,x),E(A,B,s(i),y),R(i,x,y)))}
const parts=(R,A,B,L,X)=>[E(A,B,0,1),E(A,B,L,X),once(R,A,B,L)]
const trace=(R,L,X)=>{const [A,B]=vars('traceCode traceStride');return exists([A,B],conj(...parts(R,A,B,L,X)))}
const readTrace=(R,L,X,A,B,body,proof='hyp')=>obtainAll([A,B],conj(...parts(R,A,B,L,X)),proof,unpack(parts(R,A,B,L,X),'hyp',body))
const stepAt=(R,A,B,L,i,x,y,ds=[])=>{const [j,h,t]=vars('stepIdx stepL stepR');return invoke([j,h,t],[lt(j,L),E(A,B,j,h),E(A,B,s(j),t)],R(j,h,t),[i,x,y],ds)}
const initTrace=(R)=>witnesses([1,1],pack(initial,initial,gens([i,x,y],intros(3,absurd(conflict(i,0,'hyp',zero(i)))))))
const defineTrace=(id,params,R,total)=>{
 const base=initTrace(R)
 const lastX=sameEntry(c,d,l,x,h,copyEntry(a,b,c,d,s(l),l,x,refl(s(l))),'hyp')
 const lastY=sameEntry(c,d,s(l),y,t,'hyp',change(q=>E(c,d,s(q),t),i,l,'hyp','hyp'))
 // use equalities to replace both values and the index
 const last=change(q=>R(q,h,t),l,i,sym(),change(q=>R(l,h,q),y,t,lastY,change(q=>R(l,q,y),x,h,lastX,'hyp')))
 // for the prior step, i<l gives i<s(l) and s(i)<s(l)
 const prevFixed=have(lt(i,l),strict(i,l,unsucc(i,l),'hyp'),stepAt(R,a,b,l,i,h,t,['hyp',readBack(a,b,c,d,s(l),i,h,'hyp',ltLe(i,l,s(l),'hyp',use('le_succ',l)),'hyp'),readBack(a,b,c,d,s(l),s(i),t,'hyp',succLe(s(i),l),'hyp')]))
 const eqX=change(q=>E(c,d,q,h),i,l,'hyp','hyp')
 const lastFixed=have(E(c,d,l,h),eqX,last)
 const extend=gens([i,h,t],intros(3,cases(R(i,h,t),eq(i,l),lastFixed,prevFixed)))
 const out=appendCode(a,b,s(l),y,c,d,witnesses([c,d],pack(copyEntry(a,b,c,d,s(l),0,1,posSucc(l)), 'hyp',extend)))
 const step=readTrace(R,l,x,a,b,out)
 lemma(id+'_start',params,[],trace(R,0,1),base)
 lemma(id+'_step',[...params,l,x,y],[trace(R,l,x),R(l,x,y)],trace(R,s(l),y),step)
 const next=obtain(y,R(l,x,y),total(l,x,y),witness(y,apply(id+'_step',[...params,l,x,y])))
 lemma(id+'_total',params,[],all(l,exists([x],trace(R,l,x))),induct(l,witness(1,use(id+'_start',...params)),obtain(x,trace(R,l,x),'hyp',next)))
}
const factorR=(i,x,y)=>{const [e,p]=vars('exp pow');return exists([e,p],conj(Fac(n,i,e),P(i,e,p),eq(y,mul(x,p))))}
const factorTotal=(i,x,y)=>readFactor(n,i,e,readPower(i,e,p,witness(mul(x,p),witnesses([e,p],pack('hyp','hyp','rfl')))))
const primeR=(i,x,y)=>and(imp(Pr(s(add(k,i))),eq(y,mul(x,s(add(k,i))))),imp(neg(Pr(s(add(k,i)))),eq(y,x)))
const primeTotal=(i,x,y)=>cases(exists([y],primeR(i,x,y)),Pr(s(add(k,i))),witness(mul(x,s(add(k,i))),both(intro('rfl'),intro(absurd(mp(Pr(s(add(k,i))),'hyp','hyp'))))),witness(x,both(intro(absurd(mp(Pr(s(add(k,i))),'hyp','hyp'))),intro('rfl'))))
defineTrace('scope_bertrand_factor_trace',[n],factorR,factorTotal)
defineTrace('scope_bertrand_shift_prime_trace',[k],primeR,primeTotal)
// Convert the relational trace to the exact pre-existing factor-product graph.
const factorStep=(A,B,i,x)=>{const [e,p]=vars('stepExp stepPower');return exists([e,p],conj(Fac(n,i,e),P(i,e,p),E(A,B,s(i),mul(x,p))))}
const factorSteps=(A,B,L)=>{const [i,x]=vars('idx val');return every([i,x],impl(lt(i,L),E(A,B,i,x),factorStep(A,B,i,x)))}
const factorGraph=(L,X)=>{const [A,B]=vars('productCode productStride');return exists([A,B],conj(E(A,B,0,1),E(A,B,L,X),factorSteps(A,B,L)))}
const fStep=gens([i,x],intros(2,obtain(y,E(a,b,s(i),y),readEntry(a,b,s(i)),obtainAll([e,p],conj(Fac(n,i,e),P(i,e,p),eq(y,mul(x,p))),stepAt(factorR,a,b,l,i,x,y),unpack([Fac(n,i,e),P(i,e,p),eq(y,mul(x,p))],'hyp',witnesses([e,p],pack('hyp','hyp',change(q=>E(a,b,s(i),q),y,mul(x,p),'hyp','hyp'))))))))
lemma('scope_bertrand_factor_graph_of_trace',[n,l,z],[trace(factorR,l,z)],factorGraph(l,z),readTrace(factorR,l,z,a,b,witnesses([a,b],pack('hyp','hyp',fStep))))
lemma('scope_bertrand_factor_graph_total',[n,l],[],exists([z],factorGraph(l,z)),obtain(z,trace(factorR,l,z),use('scope_bertrand_factor_trace_total',n,l),witness(z,apply('scope_bertrand_factor_graph_of_trace',[n,l,z]))))
// Obtain the exact ordinary (offset zero) primorial graph.
const ordinaryR=(i,x,y)=>and(imp(Pr(s(i)),eq(y,mul(x,s(i)))),imp(neg(Pr(s(i))),eq(y,x)))
const ordinaryGraph=(L,X)=>trace(ordinaryR,L,X)
const ordinaryLocal=gens([i,x,y],intros(3,change(q=>and(imp(Pr(q),eq(y,mul(x,q))),imp(neg(Pr(q)),eq(y,x))),s(add(0,i)),s(i),congr(t,s(t),add(0,i),i,use('zero_add',i)),stepAt((i,x,y)=>and(imp(Pr(s(add(0,i))),eq(y,mul(x,s(add(0,i))))),imp(neg(Pr(s(add(0,i)))),eq(y,x))),a,b,l,i,x,y))))
const shift0=(i,x,y)=>and(imp(Pr(s(add(0,i))),eq(y,mul(x,s(add(0,i))))),imp(neg(Pr(s(add(0,i)))),eq(y,x)))
lemma('scope_bertrand_ordinary_prime_graph_total',[l],[],exists([z],ordinaryGraph(l,z)),obtain(z,trace(shift0,l,z),use('scope_bertrand_shift_prime_trace_total',0,l),readTrace(shift0,l,z,a,b,witness(z,witnesses([a,b],pack('hyp','hyp',ordinaryLocal))))))
const formula=id=>{const r=entries.get(id);return every(r.xs,impl(...r.hs,r.goal))}
lemma('scope_bertrand_trace_total_bundle',[],[],and(formula('scope_bertrand_factor_graph_total'),and(formula('scope_bertrand_shift_prime_trace_total'),formula('scope_bertrand_ordinary_prime_graph_total'))),both(use('scope_bertrand_factor_graph_total'),both(use('scope_bertrand_shift_prime_trace_total'),use('scope_bertrand_ordinary_prime_graph_total'))))
export {once,parts,trace,readTrace,stepAt,ordinaryR,ordinaryGraph,factorGraph,factorSteps,factorStep,primeR}
if(!process.env.BERTRAND_AGG_LIB){
const id=process.argv[2]??'scope_bertrand_factor_trace_total',req=request(id),task=[req[0],req[1],'?'];if(process.env.DUMP_DIR){const fs=await import('node:fs');fs.mkdirSync(process.env.DUMP_DIR,{recursive:true});fs.writeFileSync(process.env.DUMP_DIR+'/task.json', JSON.stringify(task)+'\n');fs.writeFileSync(process.env.DUMP_DIR+'/proof.json', JSON.stringify(req)+'\n');process.exit(0)}if(process.env.BUILD_ONLY){console.log(id,JSON.stringify(task).length,JSON.stringify(req).length);process.exit(0)}const worker=prover([])
try{if(process.env.TRIAL_ONLY){const r=await worker.trials(task,[req[2]]);console.log(JSON.stringify(r.results?.[0]?.issues?.slice(0,8)),r.ok)}else{const r=await worker.verify(task,req);console.log(r.ok,r.kernel,JSON.stringify(r.trial?.issues?.slice(0,2)));if(r.ok&&r.kernel)saveResult(r,here('.work/bertrand-actual/graph-'+id))}}finally{await worker.close()}
}
