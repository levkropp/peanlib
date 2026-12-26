// Full bounded elementary prime progression theorem in first-order PA.
// No Mathlib proof, cyclotomic root theorem, or arbitrary function oracle is used.
// Final exact source credit still requires the independent native stock bridge.
import '../../tools/proofs.mjs';
import {tuple}from'./primitive-table-stage.mjs';
import {History,traceParts}from'./primitive-history-stage.mjs';
import {Trace,Cell}from'./primitive-access-stage.mjs';
import {GoodPrefix,Slack}from'./primitive-good-stage.mjs';
import './primitive-growth-stage.mjs';
import {prodParts}from'./primitive-product-stage.mjs';
import {Val,ValEq,eqVal}from'./primitive-valuation-stage.mjs';
import './primitive-valcancel-stage-projref.mjs';
import './primitive-factorperiod-stage.mjs';
import {Per,least,getLeast}from'../../.work/prime-cyclic-period-helpers.mjs';
import {factorization as Fac}from'../nat-factorization-range-product-exact/factorization-helpers.mjs';
import './primitive-factorization-ext.mjs';
import {vars,s,add,mul,eq,lt,le,neg,imp,and,conj,every,impl,all,ex,exists,gen,gens,intro,intros,obtain,obtainAll,unpack,witness,witnesses,both,pack,have,left,right,invoke,lemma,request,apply,use,mp,cases,sym,via,congr,absurd}from'../../tools/calculus.mjs';
import {power as P,factorial as F}from'../../tools/graphs.mjs';
import {divides as D,prime as Pr}from'../../tools/sequence.mjs';
import {refl,trans,weaken,ltLe,leLt,unsucc,change,posSucc,posMul,times,convert,conflict,succLe}from'../../tools/order.mjs';
import {nonzero}from'../../tools/prime.mjs';
import {dvdLE,forward,reverse}from'../../tools/divisibility.mjs';
import {dividesMul}from'../../tools/scaling.mjs';
import {dividesThrough}from'../../tools/euclid.mjs';
import {withPrime}from'../../tools/prime-divisors.mjs';
import {powPos,factPos}from'../../tools/fact.mjs';
import {pathToFileURL}from'node:url';
import {json,here,sha,line}from'../../tools/environment.mjs';
import {prover,saveResult,installReplayArtifacts}from'../../tools/prover.mjs';
const[a,K,N,H,G,x0,last,R,W,U,p,o,m,q,v,e,f,n,F0,j]=vars('finalA finalK finalN finalH finalG finalInitial finalLast finalR finalW finalU finalP finalOrder finalM finalQ finalV finalE finalF finaln finalFac finalJ');
const six=tag=>vars(Array.from({length:6},(_,i)=>tag+i).join(' '));const X=six('finalRow');const A=X[0],B=X[1],tr=Trace(a,K,N,H,G,x0,last),cell=(i,d,X)=>Cell(H,G,i,d,tuple(X));
const fullParts=(p)=>[Pr(p),Per(p,a,K),least(p,a,K),le(p,U)];
const Full=(p)=>conj(...fullParts(p));const fullExists=()=>{const z=vars('fullOrderPrime')[0];return ex(z,Full(z))};
const sameVals=(a,b)=>{const[r,e,f]=vars('finalSamePrime finalSameE finalSameF');return every([r,e,f],impl(Pr(r),Fac(a,r,e),Fac(b,r,f),eq(e,f)))};
const getProd=(i,d,X)=>{const[i0,d0]=vars('finalProdI finalProdD'),Y=six('finalProdX');return invoke([i0,d0,...Y],[lt(i0,s(N)),lt(0,d0),lt(d0,s(K)),cell(i0,d0,Y)],conj(...prodParts(a,Y)),[i,d,...X],['hyp','hyp',refl(s(K)),'hyp'],apply('primitive_dp_product_bounds',[a,K,N,H,G,x0,last]))};
const getPeriodBoth=(p)=>{const[i0,d0]=vars('finalPeriodI finalPeriodD'),Y=six('finalPeriodX');const rs=conj(imp(D(p,Y[0]),Per(p,a,d0)),imp(D(p,Y[1]),Per(p,a,d0)));return invoke([i0,d0,...Y],[lt(i0,s(N)),lt(0,d0),lt(d0,s(K)),cell(i0,d0,Y)],rs,[K,K,...X],['hyp','hyp',refl(s(K)),'hyp'],apply('primitive_dp_factor_period',[a,K,N,H,G,x0,last,p]))};
const perA=mp(D(p,A),left(imp(D(p,B),Per(p,a,K)),getPeriodBoth(p)));
const perB=mp(D(p,B),right(imp(D(p,A),Per(p,a,K)),getPeriodBoth(p)));
const pDvdU=reverse(D(p,U),Per(p,a,K),apply('primitive_period_dvd_difference',[p,a,K,U]));
const pBound=dvdLE(p,U,pDvdU,nonzero(U));
const noPA=apply('primitive_positive_period_excludes_base',[p,a,K]);
const noPK=intro(mp(D(p,a),noPA,dividesThrough(p,K,a)));
const leastParts=[lt(0,o),le(o,K),Per(p,a,o),least(p,a,o)];
const minDvd=apply('lucas_min_period_divides',[p,a,o,K]);
const noFullSame=absurd(mp(fullExists(),'hyp',witness(p,pack('hyp','hyp',change(t=>least(p,a,t),o,K,'hyp','hyp'),pBound))));
const mNotOne=intro(mp(eq(o,K),'hyp',via(mul(o,1),'ring',mul(o,m),congr(j,mul(o,j),1,m,sym()),'hyp')));
const qDivK=change(j=>D(q,j),mul(o,m),K,'hyp',dividesMul(q,o,m,'hyp'));
const qNoP=intro(mp(D(p,K),noPK,dividesThrough(p,q,K,'hyp',qDivK)));
const slackK=intro(obtain(v,eq(mul(q,v),m),'hyp',witness(v,via(mul(o,mul(q,v)),'ring',mul(o,m),congr(j,mul(o,j),mul(q,v),m),'hyp'))));
const cancelAtTop=()=>{const[i0,d0]=vars('cancelTopI cancelTopD'),Y=six('cancelTopX');return invoke([i0,d0,...Y],[lt(i0,s(N)),le(q,i0),lt(0,d0),lt(d0,s(K)),GoodPrefix(K,i0,d0),D(q,d0),Slack(q,o,d0),cell(i0,d0,Y)],ValEq(p,Y[0],Y[1]),[K,K,...X],['hyp',dvdLE(q,K,qDivK,nonzero(K)),'hyp',refl(s(K)),apply('primitive_good_top',[K,K]),qDivK,slackK,'hyp'],apply('primitive_dp_valuation_cancel',[a,K,N,H,G,x0,last,p,o,q],['hyp','hyp','hyp','hyp','hyp','hyp','hyp',qDivK,qNoP]))};
const different=obtain(m,eq(mul(o,m),K),minDvd,withPrime(m,q,cancelAtTop(),mNotOne));
const viaPer=obtain(o,conj(...leastParts),getLeast(p,a,K,'hyp','hyp'),unpack(leastParts,'hyp',cases(ValEq(p,A,B),eq(o,K),noFullSame,different)));
const valEqForP=cases(ValEq(p,A,B),D(p,A),have(Per(p,a,K),perA,viaPer),cases(ValEq(p,A,B),D(p,B),have(Per(p,a,K),perB,viaPer),apply('primitive_val_eq_nodiv',[p,A,B])));
const allFactors=gens([p,e,f],intros(3,eqVal(p,A,B,e,f,valEqForP,apply('scope_factorization_value_prime',[A,p,e]),apply('scope_factorization_value_prime',[B,p,f]))));
const extEq=invoke([j,v],[neg(eq(j,0)),neg(eq(v,0)),sameVals(j,v)],eq(j,v),[A,B],[nonzero(A),nonzero(B),allFactors],use('scope_factorization_scalar_ext_direct'));
const growth=apply('primitive_dp_even_product_strict',[a,K,N,H,G,x0,last,K,K,...X,R,W],['hyp','hyp','hyp','hyp',refl(s(K)),apply('primitive_good_top',[K,K]),'hyp','hyp','hyp','hyp']);
const contradiction=unpack(prodParts(a,X),getProd(K,K,X),conflict(B,A,growth,change(j=>le(A,j),A,B,extEq,refl(A))));
lemma('primitive_full_order_exists_bounded',[a,K,N,H,G,x0,last,R,W,U,...X],[tr,le(2,a),lt(0,K),lt(K,s(N)),D(K,a),P(2,K,R),P(2,R,W),lt(W,a),P(a,K,add(U,1)),lt(0,U),cell(K,K,X)],fullExists(),['dne',intro(contradiction)]);

// Make a concrete sufficiently large base multiple of both K and n!, and
// retain a computable upper bound U=a^Kâˆ’1 for constructive host extraction.
const base=mul(mul(K,F0),add(W,1));
const baseK=witness(mul(F0,add(W,1)),'ring'),baseF=witness(mul(K,add(W,1)),'ring');
const Fpos=factPos(n,F0),KFpos=posMul(K,F0,'hyp',Fpos),Wpos=powPos(2,R,W,posSucc(1),'hyp');
const baseTwo=convert(2,base,mul(1,2),base,times(1,mul(K,F0),2,add(W,1),KFpos,change(t=>le(2,t),s(W),add(W,1),'ring',succLe(1,W,Wpos))),'ring','ring');
const Wbase=ltLe(W,add(W,1),base,change(t=>lt(W,t),s(W),add(W,1),'ring',refl(s(W))),convert(add(W,1),base,mul(1,add(W,1)),base,times(1,mul(K,F0),add(W,1),add(W,1),KFpos,refl(add(W,1))),'ring','ring'));
const basePos=trans(1,2,base,use('le_succ',1),baseTwo);
const Upos=unsucc(1,U,change(j=>le(2,j),add(U,1),s(U),'ring',trans(2,base,add(U,1),baseTwo,apply('primitive_positive_power_ge_base',[base,K,add(U,1)],[basePos,'hyp','hyp']))));
const boundedResult=(p)=>conj(Pr(p),lt(n,p),M(p),le(p,U));
function M(p){return ['modEq',K,p,1]}
// Use the actual first-order modular-equivalence graph, not a relation symbol.
import {modEq as ModEq} from '../../tools/graphs.mjs';
const boundedParts=p=>[Pr(p),lt(n,p),ModEq(K,p,1),le(p,U)];
const boundedGoal=()=>{const z=vars('boundedPrime')[0];return ex(z,conj(...boundedParts(z)))};
const fullBaseParts=p=>[Pr(p),Per(p,base,K),least(p,base,K),le(p,U)];
const fullBase=obtain(p,conj(...fullBaseParts(p)),apply('primitive_full_order_exists_bounded',[base,K,K,H,G,x0,last,R,W,U,...X],['hyp',baseTwo,'hyp',refl(s(K)),baseK,'hyp','hyp',Wbase,'hyp',Upos,'hyp']),unpack(fullBaseParts(p),'hyp',unpack([lt(n,p),ModEq(K,p,1)],apply('primitive_full_order_progression',[p,base,K,n,F0],['hyp','hyp','hyp','hyp','hyp',baseF]),witness(p,pack('hyp','hyp','hyp','hyp')))));
const getTopCell=obtainAll(X,Cell(H,G,K,K,tuple(X)),apply('primitive_dp_trace_cell_total',[base,K,K,H,G,x0,last,K,K],['hyp',refl(s(K)),refl(s(K))]),fullBase);
const topHistory=obtain(last,History(base,K,K,last),invoke([j],[],ex(v,History(base,K,j,v)),[K],[],apply('primitive_dp_history_total',[base,K])),obtainAll([H,G,x0],conj(...traceParts(base,K,K,H,G,x0,last)),'hyp',getTopCell));
lemma('primitive_prime_progression_bounded',[K,n,R,W,F0,U],[lt(0,K),F(n,F0),P(2,K,R),P(2,R,W),P(base,K,add(U,1))],boundedGoal(),topHistory);
export {base,boundedParts};
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){const pa=json('pa.json'),known=new Set(pa.map(e=>e[0])),name='primitive_prime_progression_bounded',req=request(name);if(req[2][0]==='library')req[2][1]=req[2][1].filter(e=>!known.has(e[0]));const task=['pa',req[1],'?'],id=name+'_'+sha(line(task)).slice(0,16),worker=prover(pa);try{const r=await worker.verify(task,req,{retainArtifacts:true});if(!r.ok){console.log(r.trial.issues?.map(x=>({reason:x.reason,path:x.path})));throw Error('PA final bounded prime progression rejected')}const dir=here('.work/primitive-progression-stage',id);saveResult(r,dir);installReplayArtifacts(r,dir);console.log('VERIFIED PA PREREQUISITE',id)}finally{await worker.close()}}




