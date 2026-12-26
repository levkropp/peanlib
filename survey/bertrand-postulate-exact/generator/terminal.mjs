import './product-bound.mjs'
import './primorial-bound.mjs'
import './main-ineq.mjs'
import './finite-window.mjs'
import {NoPrime,CB,factorGraphFor} from './aggregation-support.mjs'
import {ordinaryR,ordinaryGraph,trace,once,readTrace,stepAt} from './aggregation-total.mjs'
import {bin,closedEq} from './bertrand-binary-arith.mjs'
import {factorization as Fac} from '../choose-carry-count/factorization-helpers.mjs'
import {vars,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,gen,gens,intro,intros,unpack,obtain,obtainAll,via,sym,rw,lemma,apply,use,have,invoke,spec,induct,request,refs,mp,both,left,right,cases,absurd,congr,witness,witnesses,pack,entries,lower} from '../../tools/calculus.mjs'
import {entry as E,prime as Pr} from '../../tools/sequence.mjs'
import {power as P,choose as C,quotient as Q,sqrt as S} from '../../tools/graphs.mjs'
import {refl,zero,fromEq,trans,plus,times,timesLt,convert,change,ltLe,weaken,posSucc,notLt,notLe,strict,unsucc,eqLE,conflict,leLt,posMul,succLe} from '../../tools/order.mjs'
import {readPower} from '../../tools/recursion.mjs'
import {readQ} from '../../tools/log-division.mjs'
import {readRoot} from '../../tools/sqrt.mjs'
import {readChoose} from '../../tools/pascal.mjs'
import {toQuot} from '../../tools/division.mjs'
import {pos} from '../../tools/divisibility.mjs'
import {prover,saveResult} from '../../tools/prover.mjs'
import {here} from '../../tools/environment.mjs'
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
const [n,r,q,x,u,v,w,p,a,b,c,d,m,z,J,h]=vars('n r q coeff sqrtpow fourq fourn prime A B C D primorial product J tmp')
const factorStepsFor=(coeff,A,B,L)=>{const [i,y,e,p]=vars('i y e p');return every([i,y],impl(lt(i,L),E(A,B,i,y),exists([e,p],conj(Fac(coeff,i,e),P(i,e,p),E(A,B,s(i),mul(y,p))))))}
const fs=(n,a,b,L,z)=>[E(a,b,0,1),E(a,b,L,z),factorStepsFor(n,a,b,L)]
const Formula=id=>{const r=entries.get(id);return every(r.xs,impl(...r.hs,r.goal))}
const using=(id,ts,ds=[],proof='hyp')=>{const row=entries.get(id);return invoke(row.xs,row.hs,row.goal,ts,ds,proof)}
const T='scope_bertrand_trace_total_bundle',A='scope_bertrand_central_range_factorization',B='scope_bertrand_product_vs_primorial',D='scope_bertrand_primorial_upper',M='scope_bertrand_main_inequality_graph',W='scope_bertrand_finite_window'
const factorTotal=left(and(Formula('scope_bertrand_shift_prime_trace_total'),Formula('scope_bertrand_ordinary_prime_graph_total')),'hyp')
const primTotal=right(Formula('scope_bertrand_shift_prime_trace_total'),right(Formula('scope_bertrand_factor_graph_total'),'hyp'))
const posN=trans(1,3,n,witness(2,'ring'),'hyp')
const twoN=mul(2,n)
const qLarge=toQuot(twoN,3,q,2,convert(mul(3,2),twoN,mul(2,3),twoN,times(2,2,3,n,refl(2),'hyp')),posSucc(2),'hyp')
const leProduct=using(B,[n,r,q,x,u,a,b,z,c,d,m],[posN,'hyp','hyp','hyp','hyp','hyp','hyp','hyp','hyp','hyp'])
const mUpper=using(D,[c,d,q,m,v],[qLarge,'hyp','hyp','hyp','hyp'])
const eqZX=using(A,[n,q,x,z])
const bound=change(t=>le(t,mul(u,v)),z,x,sym(eqZX),trans(z,mul(u,m),mul(u,v),leProduct,times(u,u,m,v,refl(u),mUpper)))
const upperBody=obtain(z,factorGraphFor(x,s(q),z),using('scope_bertrand_factor_graph_total',[x,s(q)],[],factorTotal),obtainAll([a,b],conj(...fs(x,a,b,s(q),z)),'hyp',unpack(fs(x,a,b,s(q),z),'hyp',obtain(m,ordinaryGraph(q,m),using('scope_bertrand_ordinary_prime_graph_total',[q],[],primTotal),readTrace(ordinaryR,q,m,c,d,bound)))))
const upperHs=[lt(2,n),NoPrime(n),S(twoN,r),Q(twoN,3,q),CB(n,x),P(twoN,r,u),P(4,q,v)]
// The terminal theorem will discharge these exact four component formulas
// by actual stock-checked Derives.app on independent receipt derivations.
lemma('scope_bertrand_central_upper_conditional',[n,r,q,x,u,v],[Formula(T),Formula(A),Formula(B),Formula(D),...upperHs],le(x,mul(u,v)),upperBody)
const U='scope_bertrand_central_upper_conditional'
// Independent prior lower bundle formula, checked exactly against immutable
// task bytes. The proof is not inlined into terminal PA checker.
const [ln,lv,lx]=vars('lowerN lowerV lowerX')
const lowerStrict=every([ln,lv,lx],impl(le(4,ln),P(4,ln,lv),CB(ln,lx),lt(lv,mul(ln,lx))))
const lowerWeak=every([ln,lv,lx],impl(lt(0,ln),P(4,ln,lv),CB(ln,lx),le(lv,mul(mul(2,ln),lx))))
const lowerBundle=and(lowerStrict,lowerWeak)
const lowerTask=JSON.parse(readFileSync(here('.work/choose-carry-count/graph-scope_central_binomial_lower_bundle/task.json')))
assert.deepEqual(lower(lowerBundle),lowerTask[1])
const [goalP]=vars('goalPrime')
const goal=exists([goalP],conj(Pr(goalP),lt(n,goalP),le(goalP,twoN)))
const notExistsPrime=gen(p,intros(2,notLe(p,twoN,intro(mp(goal,'hyp',witness(p,pack('hyp','hyp','hyp')))))))
const small=using(W,[n],[pos(n),ltLe(n,bin(512),bin(521), 'hyp',witness(bin(9),closedEq(add(bin(512),bin(9)),bin(521))))])
const fourLe=trans(4,bin(512),n,witness(bin(508),closedEq(add(4,bin(508)),bin(512))),'hyp')
const threeLe=trans(3,4,n,use('le_succ',3),fourLe)
const oldStrict=invoke([ln,lv,lx],[le(4,ln),P(4,ln,lv),CB(ln,lx)],lt(lv,mul(ln,lx)),[n,w,x],[fourLe,'hyp','hyp'],left(lowerWeak))
const centralUpper=apply(U,[n,r,q,x,u,v],['hyp','hyp','hyp','hyp',threeLe,'hyp','hyp','hyp','hyp','hyp','hyp'])
const mainUpper=using(M,[n,r,q,u,v,w])
const contradiction=conflict(w,mul(n,x),oldStrict,trans(mul(n,x),mul(mul(n,u),v),w,convert(mul(n,x),mul(mul(n,u),v),mul(n,x),mul(n,mul(u,v)),times(n,n,x,mul(u,v),refl(n),centralUpper)),mainUpper))
const large=['dne',intro(have(NoPrime(n),notExistsPrime,readRoot(twoN,r,readQ(twoN,3,q,readChoose(twoN,n,x,readPower(twoN,r,u,readPower(4,q,v,readPower(4,n,w,contradiction))))))))]
const fsBundle=[Formula(T),Formula(A),Formula(B),Formula(D),Formula(M),Formula(W),lowerBundle]
// All seven closed component formulas are premises. The only source theorem
// credited comes from formally discharging every premise.
// For formal discharge of entire premise formulas the actual target must
// put closed premises before the universal binder, not after it.
const finalFormula=all(n,imp(neg(eq(n,0)),goal))
const finalTerm=gen(n,intro(cases(goal,lt(n,bin(512)),small,have(le(bin(512),n),notLt(n,bin(512)),large))))
lemma('scope_bertrand_closed_conditional',[],fsBundle,finalFormula,finalTerm)
export {fsBundle,finalFormula,Formula}
const id=process.argv[2]??'scope_bertrand_closed_conditional',req=request(id),task=[req[0],req[1],'?'];if(process.env.DUMP_DIR){const fs=await import('node:fs');fs.mkdirSync(process.env.DUMP_DIR,{recursive:true});fs.writeFileSync(process.env.DUMP_DIR+'/task.json',JSON.stringify(task)+'\n');fs.writeFileSync(process.env.DUMP_DIR+'/proof.json',JSON.stringify(req)+'\n');fs.writeFileSync(process.env.DUMP_DIR+'/discharged-target.json',JSON.stringify(lower(finalFormula))+'\n');process.exit(0)}
if(process.env.BUILD_ONLY){console.log(id,JSON.stringify(task).length,JSON.stringify(req).length);process.exit(0)}const worker=prover([])
try{if(process.env.TRIAL_ONLY){const r=await worker.trials(task,[req[2]]);console.log(JSON.stringify(r.results?.[0]?.issues?.slice(0,8)),r.ok)}else{const r=await worker.verify(task,req);console.log(r.ok,r.kernel,JSON.stringify(r.trial?.issues?.slice(0,2)));if(r.ok&&r.kernel)saveResult(r,here('.work/bertrand-actual/graph-'+id))}}finally{await worker.close()}
