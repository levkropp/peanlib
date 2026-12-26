import './aggregation-total.mjs'
import './bertrand-binary-arith.mjs'
import {readFileSync} from 'node:fs'
import {createHash} from 'node:crypto'
import {strict as assert} from 'node:assert'
import {factorization as Fac} from '../choose-carry-count/factorization-helpers.mjs'
import {trace,ordinaryR,ordinaryGraph,factorGraph,factorSteps,factorStep,once,parts,readTrace,stepAt} from './aggregation-total.mjs'
import {vars,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,gen,gens,intro,intros,unpack,obtain,obtainAll,via,sym,rw,lemma,apply,use,have,invoke,spec,induct,request,refs,mp,both,left,right,cases,absurd,congr,witness,witnesses,pack,entries,lower} from '../../tools/calculus.mjs'
import {entry as E,prime as Pr,divides as dvd} from '../../tools/sequence.mjs'
import {power as P,choose as C,quotient as Q,odd as O,sqrt as S} from '../../tools/graphs.mjs'
import {refl,zero,fromEq,trans,plus,times,timesLt,convert,change,ltLe,weaken,posSucc,notLt,notLe,strict,unsucc,eqLE,conflict,leLt} from '../../tools/order.mjs'
import {nonzero} from '../../tools/prime.mjs'
import {choosePos} from '../../tools/choose.mjs'
import {prover,saveResult} from '../../tools/prover.mjs'
import {here} from '../../tools/environment.mjs'
const [n,p,q,e,x,y,z,l,i,j,a,b,c,d,t,k,u,v,w]=vars('num prime quot exp coeff val end length idx j A B C D tmp k U V W')
const sha=data=>createHash('sha256').update(data).digest('hex')
const db=new Map()
function addPrior(rel,targetId){
 const base=here(rel),pa=readFileSync(base+'/proof.json'),ta=readFileSync(base+'/task.json'),r=JSON.parse(readFileSync(base+'/evidence.json'))
 assert.equal(sha(pa),r.sha256.proof);assert.equal(sha(ta),r.sha256.task)
 const proof=JSON.parse(pa),task=JSON.parse(ta);assert.deepEqual(proof.slice(0,2),task.slice(0,2));assert.equal(proof[2][0],'library')
 for(const row of proof[2][1]){if(db.has(row[0]))assert.deepEqual(db.get(row[0])[1],row[1]);else db.set(row[0],row)}
 if(targetId){const row=[targetId,task[1],proof[2][2]];if(db.has(targetId))assert.deepEqual(db.get(targetId)[1],row[1]);else db.set(targetId,row)}
}
const upstream='.work/bertrand-actual/upstream/survey/'
addPrior(upstream+'nat-rootlane-choose-interval/evidence/struct_dc0df24aac3ccde9','scope_choose_factorization_central_zero')
addPrior(upstream+'nat-rootlane-choose-log/evidence/struct_a5fdbf8bd5a817a8','scope_choose_pow_factorization_le')
addPrior(upstream+'nat-rootlane-choose-log/evidence/struct_df881e8cdcf7786f','scope_choose_factorization_le_one_exact')
addPrior(upstream+'nat-rootlane-primorial-power/evidence/scope_primorial_power_bundle','scope_primorial_power_bundle')
addPrior('.work/choose-carry-count/graph-scope_factorization_range_product_bundle','scope_factorization_range_product_bundle')
function raw(name){if(entries.has(name)){if(db.has(name))assert.deepEqual(entries.get(name).formula,db.get(name)[1]);return}const r=db.get(name);assert(r,'missing receipt lemma '+name);entries.set(name,{formula:r[1],script:r[2]});for(const dep of refs(r[2]))if(db.has(dep))raw(dep)}
function pin(name,xs,hs,goal){raw(name);const r=entries.get(name);assert.deepEqual(lower(every(xs,impl(...hs,goal))),r.formula,name+' exact formula');Object.assign(r,{xs,hs,goal})}
const CB=(n,x)=>C(mul(2,n),n,x),twoN=mul(2,n)
const NoPrime=n=>{const p=vars('P')[0];return all(p,impl(Pr(p),lt(n,p),lt(mul(2,n),p)))}
const Support=(x,l)=>{const [p,e]=vars('supportPrime supportExp');return every([p,e],impl(Pr(p),le(l,p),Fac(x,p,e),eq(e,0)))}
const intZeroGoal=(p,n)=>{const [x,e]=vars('coefficient expo');return every([x,e],impl(CB(n,x),Fac(x,p,e),eq(e,0)))}
pin('scope_choose_factorization_central_zero',[p,n],[lt(2,n),le(p,n),lt(twoN,mul(3,p))],intZeroGoal(p,n))
pin('scope_factorization_range_product_bound',[x,l,z],[neg(eq(x,0)),Support(x,l),factorGraphFor(x,l,z)],eq(z,x))
function factorGraphFor(n,l,z){
 const [a,b,i,y,e,p]=vars('a b i y e p')
 return exists([a,b],conj(E(a,b,0,1),E(a,b,l,z),every([i,y],impl(lt(i,l),E(a,b,i,y),exists([e,p],conj(Fac(n,i,e),P(i,e,p),E(a,b,s(i),mul(y,p))))))))
}
const factorTotalAt=(x,l)=>use('scope_bertrand_factor_graph_total',x,l)
const ltLimit=ltLe(twoN,mul(3,s(q)),mul(3,p),apply('quotient_upper',[twoN,3,q],[posSucc(2),'hyp']),times(3,3,s(q),p,refl(3),'hyp'))
const zeroSmall=invoke([u,v],[CB(n,u),Fac(u,p,v)],eq(v,0),[x,e],[],apply('scope_choose_factorization_central_zero',[p,n],['hyp','hyp',ltLimit]))
const freshP=vars('freshPrime')[0]
const noPrimeAt=invoke([freshP],[Pr(freshP),lt(n,freshP)],lt(twoN,freshP),[p],['hyp',notLe(p,n)])
const zeroLarge=invoke([u,v],[CB(n,u),Fac(u,p,v)],eq(v,0),[x,e],[],apply('scope_factorization_central_zero_of_lt',[p,n],[noPrimeAt]))
const allSupport=gens([p,e],intros(3,cases(eq(e,0),le(p,n),zeroSmall,zeroLarge)))
lemma('scope_bertrand_central_support',[n,q,x],[lt(2,n),NoPrime(n),Q(twoN,3,q),CB(n,x)],Support(x,s(q)),allSupport)
const cNonzero=nonzero(x,choosePos(twoN,n,x,witness(n,'ring')))
const boundProof=apply('scope_factorization_range_product_bound',[x,s(q),z],[cNonzero,apply('scope_bertrand_central_support',[n,q,x]),'hyp'])
lemma('scope_bertrand_central_range_factorization',[n,q,x,z],[lt(2,n),NoPrime(n),Q(twoN,3,q),CB(n,x),factorGraphFor(x,s(q),z)],eq(x,z),sym(boundProof))
export {pin,raw,NoPrime,Support,CB,factorGraphFor}
if(!process.env.BERTRAND_SUPPORT_LIB){
const id=process.argv[2]??'scope_bertrand_central_range_factorization',req=request(id),task=[req[0],req[1],'?'];if(process.env.DUMP_DIR){const fs=await import('node:fs');fs.mkdirSync(process.env.DUMP_DIR,{recursive:true});fs.writeFileSync(process.env.DUMP_DIR+'/task.json', JSON.stringify(task)+'\n');fs.writeFileSync(process.env.DUMP_DIR+'/proof.json', JSON.stringify(req)+'\n');process.exit(0)}if(process.env.BUILD_ONLY){console.log(id,JSON.stringify(task).length,JSON.stringify(req).length);process.exit(0)}const worker=prover([])
try{if(process.env.TRIAL_ONLY){const r=await worker.trials(task,[req[2]]);console.log(JSON.stringify(r.results?.[0]?.issues?.slice(0,8)),r.ok)}else{const r=await worker.verify(task,req);console.log(r.ok,r.kernel,JSON.stringify(r.trial?.issues?.slice(0,2)));if(r.ok&&r.kernel)saveResult(r,here('.work/bertrand-actual/graph-'+id))}}finally{await worker.close()}
}
