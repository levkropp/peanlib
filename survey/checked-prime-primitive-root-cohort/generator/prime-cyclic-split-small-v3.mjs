import '../tools/proofs.mjs'
import './prime-cyclic-rootunity-helpers.mjs'
import './prime-cyclic-flt-helpers.mjs'
import './prime-power-euler-helpers.mjs'
import {phiPrime} from '../tools/totient-prime.mjs'
import {totient as Tot} from '../tools/graphs.mjs'
import './prime-cyclic-orders-helpers.mjs'
import './prime-cyclic-powercong-helpers.mjs'
import {Per,least,getLeast,multPeriod,openPer} from './prime-cyclic-period-helpers.mjs'
import {Ord,positiveOrd,ordIff,ordDvd,ordPer,splitRep,splitGoal} from './prime-cyclic-orders-helpers.mjs'
import {counterExists} from './prime-cyclic-rootunity-helpers.mjs'
import {pc} from './prime-cyclic-powercong-helpers.mjs'
import {entries,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,ap,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr,request,pack} from '../tools/calculus.mjs'
import {zero,refl,strict,ne,posSucc,change,ltLe,leLt,weaken,succLe,unsucc,conflict,eqLE,fromEq,timesLt,posMul,prev} from '../tools/order.mjs'
import {power as P,modEq as M,coprime as C,sub as Sub,quotient as Quot} from '../tools/graphs.mjs'
import {prime as Pr,divides as dvd} from '../tools/sequence.mjs'
import {iff,forward,reverse,pos,factor,dvdLE} from '../tools/divisibility.mjs'
import {readPower,samePower} from '../tools/recursion.mjs'
import {zeroPower,peelPower,stepPower,monoPow} from '../tools/power.mjs'
import {sameMod,msym,mtrans,changeM} from '../tools/modular.mjs'
import {commonOne,selfDvd,dividesThrough} from '../tools/euclid.mjs'
import {cancelCoprime,factorLeft,factorRight} from '../tools/scaling.mjs'
import {outL} from '../tools/lcm.mjs'
import {primeSplit,primeC,bound,nonzero,primeNz,nonunit} from '../tools/prime.mjs'
import {strongInduction,withPrime} from '../tools/prime-divisors.mjs'
import {powPos} from '../tools/fact.mjs'
import {readR,remBound,sameRemainder} from '../tools/mod-order.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
const [N,q,e,Q,d,r,t,a,b,z,w,x,y,k,g,h,i,j,c,L,A,B]=vars('N q e Q d r t a b z w x y k g h i j c L A B');
const p=s(N);
const nPos=unsucc(1,N,bound(p));
const subN=both(intro('ring'),intro(absurd(conflict(1,p,bound(p),'hyp'))));
const ndvd=(a,h,nz)=>intro(conflict(a,p,h,dvdLE(p,a,'hyp',nz)));
const fltPer=(a)=>readPower(a,N,w,witness(w,both('hyp',apply('euler_totient_all',[p,a,N,w],[primeC(p,a,'hyp',ndvd(a,'hyp',nonzero(a,'hyp'))),phiPrime(p,N,'hyp','rfl'),'hyp']))));
lemma('primitive_flt_period',[N,a],[Pr(p),lt(0,a),lt(a,p)],Per(p,a,N),fltPer(a));
const rPos=powPos(q,e,r,weaken(1,q,bound(q)),'hyp');
const qMul=eq(Q,mul(r,q));
const tNz=intro(mp(eq(N,0),nonzero(N,nPos),via(mul(Q,t),sym(),rw(t,0,'hyp'))));
const K=mul(r,t);
const kPos=posMul(r,t,rPos,pos(t,tNz));
const kLt=change(f=>lt(K,f),mul(Q,t),N,'hyp',change(f=>lt(K,f),mul(mul(q,r),t),mul(Q,t),congr(c,mul(c,t),mul(q,r),Q,via(mul(r,q),'ring',sym())),
  change(f=>lt(K,f),mul(q,K),mul(mul(q,r),t),'ring',change(f=>lt(f,mul(q,K)),mul(1,K),K,'ring',timesLt(1,q,K,K,bound(q),kPos,refl(K))))));
const nExp=eq(mul(t,Q),N);
const pPer=reverse(Per(p,b,Q),Per(p,a,mul(t,Q)),apply('primitive_period_power',[p,a,t,b,Q]),change(f=>Per(p,a,f),N,mul(t,Q),sym(),apply('primitive_flt_period',[N,a])));
const wrongPeriod=mp(M(p,z,1),'hyp',obtain(w,and(P(a,K,w),M(p,w,1)),change(f=>Per(p,a,f),mul(t,r),K,'ring',forward(Per(p,b,r),Per(p,a,mul(t,r)),apply('primitive_period_power',[p,a,t,b,r]))),unpack([P(a,K,w),M(p,w,1)],'hyp',change(f=>M(p,f,1),w,z,samePower(a,K,w,z),'hyp'))));
const bNot=intro(wrongPeriod);
const dEqQ=cases(eq(d,Q),eq(d,Q),'hyp',absurd(mp(Per(p,b,r),'hyp',ordPer(p,b,d,r,'hyp',apply('primitive_prime_power_proper_divisor',[q,e,Q,r,d],['hyp','hyp','hyp',ordDvd(p,b,d,Q,'hyp','hyp'),'hyp'])))));
const ordQ=obtain(d,Ord(p,b,d),apply('primitive_order_from_period',[p,b,Q],[powPos(q,s(e),Q,weaken(1,q,bound(q)),'hyp'),'hyp']),
  have(eq(d,Q),dEqQ,witness(b,change(f=>Ord(p,b,f),d,Q,'hyp','hyp'))));
const rootFields=[lt(0,a),lt(a,p),P(a,K,z),neg(M(p,z,1))];
const ppOrder=factor(Q,N,t,readPower(q,e,r,have(qMul,samePower(q,s(e),Q,mul(r,q),'hyp',stepPower(q,e,r)),
  have(nExp,via(mul(Q,t),'ring','hyp'),obtainAll([a,z],conj(...rootFields),apply('scope_prime_root_of_unity_not_all',[N,K],['hyp',kPos,kLt]),unpack(rootFields,'hyp',readPower(a,t,b,have(Per(p,b,Q),pPer,have(neg(Per(p,b,r)),bNot,ordQ)))))))));
console.log('order prime powers');lemma('primitive_order_prime_power',[N,q,e,Q],[Pr(p),Pr(q),P(q,s(e),Q),dvd(Q,N)],ex(b,Ord(p,b,Q)),ppOrder);
const cpPowGoal=(d,q,k)=>{const Q=v('power');return all(Q,imp(P(q,k,Q),C(d,Q)))};
const cpPowBase=gen(Q,intro(gen(c,intros(2,apply('dvd_one',[c],[change(f=>dvd(c,f),Q,1,zeroPower(q,Q),'hyp')])))));
const y0=v('qpow');const cpPowIH=invoke([y0],[P(q,k,y0)],C(d,y0),[r]);
const cpPowStep=gen(Q,intro(peelPower(q,k,Q,r,have(C(d,r),cpPowIH,gen(c,intros(2,commonOne(d,r,c,'hyp',
 cancelCoprime(c,r,q,change(f=>dvd(c,f),Q,mul(r,q),'hyp','hyp'),apply('nat_coprime_of_dvd_left',[c,d,q])))))))));
lemma('primitive_coprime_power',[d,q],[C(d,q)],all(k,cpPowGoal(d,q,k)),induct(k,cpPowBase,cpPowStep));
const BaseOrder=Ord(p,1,1);
const onePer=gen(k,both(intro(use('one_divides',k)),intro(witness(1,both(spec(i,P(1,i,1),k,use('power_one_base')),use('nat_mod_eq_refl',p,1))))));
lemma('primitive_order_one',[N],[],BaseOrder,both(posSucc(0),onePer));
const OrderExists=(p,t)=>{const g=v('generator');return ex(g,Ord(p,g,t))};
const inductGoal=(N,t)=>impl(lt(0,t),dvd(t,N),OrderExists(p,t));
function stepOrder(T,ih){
 const eNz=intro(mp(dvd(q,d),'hyp',change(f=>dvd(q,f),T,d,via(mul(Q,d),'hyp',mul(1,d),congr(L,mul(L,d),Q,1,zeroPower(q,Q,change(f=>P(q,f,Q),e,0,'hyp','hyp'))),'ring'),'hyp')));
 const dNz=intro(mp(eq(T,0),nonzero(T,'hyp'),via(mul(Q,d),'hyp',rw(d,0,'hyp'))));
 // Show Q≥q≥2 using power monotonicity from exponent one.
 const qLe=monoPow(q,1,e,q,Q,weaken(1,q,bound(q)),pos(e,eNz),use('power_at_one',q),'hyp');
 const Qbig=ltLe(1,q,Q,bound(q),qLe);
 const dLt=change(f=>lt(d,f),mul(Q,d),T,sym(),change(f=>lt(f,mul(Q,d)),mul(1,d),d,'ring',timesLt(1,Q,d,d,Qbig,pos(d,dNz),refl(d))));
 const Qdvd=dividesThrough(Q,T,N,witness(d,sym()),'hyp');
 const ddvd=dividesThrough(d,T,N,witness(Q,via(mul(Q,d),'ring',sym())),'hyp');
 const cDq=apply('coprime_symm',[q,d],[primeC(q,d,'hyp','hyp')]);
 const cDQ=invoke([c],[P(q,e,c)],C(d,c),[Q],['hyp'],spec(k,cpPowGoal(d,q,k),e,apply('primitive_coprime_power',[d,q],[cDq])));
 const cQd=apply('coprime_symm',[d,Q],[cDQ]);
 const ordG=apply('primitive_order_prime_power',[N,q,i,Q],['hyp','hyp',change(f=>P(q,f,Q),e,s(i),'hyp','hyp'),Qdvd]);
 const ordH=mp(dvd(d,N),mp(lt(0,d),ih(d,dLt),pos(d,dNz)),ddvd);
 const ordProd=witness(mul(g,h),change(f=>Ord(p,mul(g,h),f),mul(Q,d),T,sym(),apply('primitive_order_mul_coprime',[p,g,h,Q,d],['hyp','hyp',cQd])));
 const bothOrders=obtain(g,Ord(p,g,Q),ordG,obtain(h,Ord(p,h,d),ordH,ordProd));
 const ePred=obtain(i,eq(e,s(i)),prev(e,eNz),bothOrders);
 const extracted=obtainAll([e,Q,d],conj(P(q,e,Q),eq(T,mul(Q,d)),neg(dvd(q,d))),mp(lt(0,T),spec(L,splitGoal(q,L),T,apply('primitive_prime_power_split',[q]))),unpack([P(q,e,Q),eq(T,mul(Q,d)),neg(dvd(q,d))],'hyp',ePred));
 const nonone=withPrime(T,q,extracted);
 return intros(2,cases(OrderExists(p,T),eq(T,1),witness(1,change(f=>Ord(p,1,f),1,T,sym(),use('primitive_order_one',N))),nonone))
}
console.log('order all divisors');lemma('primitive_order_all_divisors',[N],[Pr(p)],all(t,inductGoal(N,t)),strongInduction(t=>inductGoal(N,t),stepOrder));
const fullOrder=ap(spec(L,inductGoal(N,L),N,apply('primitive_order_all_divisors',[N])),[lt(0,N),nPos],[dvd(N,N),selfDvd(N)]);
lemma('scope_prime_primitive_unbounded',[N],[Pr(p)],OrderExists(p,N),fullOrder);
import './prime-cyclic-lucas-helpers.mjs'
import {NotReduced,everyResidue} from './prime-cyclic-lucas-helpers.mjs'
const [res,pre,Np,ep,vv,zz]=vars('res predecessor prime exp val result');
const transportPer=(p,g,res,k,dir)=>{const src=dir?g:res,dst=dir?res:g;const h=dir?msym(p,res,g):'hyp';const [z,w]=vars('source power target power');return openPer(p,src,k,z,readPower(dst,k,w,witness(w,both('hyp',mtrans(p,w,z,1,msym(p,z,w,pc(p,src,dst,k,z,w,h,'hyp','hyp')),'hyp')))))};
lemma('primitive_order_residue',[N,g,res,d],[Ord(p,g,d),M(p,res,g)],Ord(p,res,d),both(positiveOrd(p,g,d),gen(k,both(intro(ordDvd(p,g,d,k,'hyp',transportPer(p,g,res,k,false))),intro( // reverse per from d divides k
  openPer(p,g,k,z,readPower(res,k,w,witness(w,both('hyp',mtrans(p,w,z,1,msym(p,z,w,pc(p,g,res,k,z,w,msym(p,res,g),'hyp','hyp')),'hyp')))),ordPer(p,g,d,k,'hyp','hyp')))))));
const fullPer=(g)=>ordPer(p,g,N,N,'hyp',selfDvd(N));
const zeroPowerContra=openPer(p,res,N,z,mp(eq(0,1),ne(0,1,posSucc(0)),apply('nat_mod_eq_eq_of_lt_of_lt',[p,0,1],[change(f=>M(p,f,1),z,0,apply('power_zero_base',[pre,z],[change(f=>P(0,f,z),N,s(pre),'hyp',change(f=>P(f,N,z),res,0,'hyp','hyp'))]),'hyp'),posSucc(N),bound(p)])),fullPer(res));
const residueNZ=intro(obtain(pre,eq(N,s(pre)),prev(N,nonzero(N,nPos)),zeroPowerContra));
const finiteOrder=(p,N)=>{const g=v('generator');return exists([g],conj(lt(0,g),lt(g,p),Ord(p,g,N)))};
const boundedOrd=obtain(g,Ord(p,g,N),apply('scope_prime_primitive_unbounded',[N]),readR(g,p,res,have(Ord(p,res,N),apply('primitive_order_residue',[N,g,res,N],['hyp',sameRemainder(g,p,res)]),witness(res,pack(pos(res,residueNZ),remBound(g,p,res,posSucc(N)),'hyp')))));
lemma('primitive_order_bounded',[N],[Pr(p)],finiteOrder(p,N),boundedOrd);
const qQuot=(q,k,t)=>apply('quotient_unique',[N,q,k,t],['hyp',apply('division_quotient',[N,q,t,0],[both(apply('nat_prime_pos',[q]),via(mul(q,t),'ring','hyp'))])]);
const tPos=pos(t,intro(mp(eq(N,0),nonzero(N,nPos),via(mul(q,t),sym(),rw(t,0,'hyp')))));
const tLt=change(f=>lt(t,f),mul(q,t),N,'hyp',change(f=>lt(f,mul(q,t)),mul(1,t),t,'ring',timesLt(1,q,t,t,bound(q),tPos,refl(t))));
const kPositive=change(f=>lt(0,f),t,k,sym(qQuot(q,k,t)),tPos);
const kLess=change(f=>lt(f,N),t,k,sym(qQuot(q,k,t)),tLt);
const noShort=intro(conflict(k,N,kLess,dvdLE(N,k,ordDvd(p,g,N,k,'hyp',witness(z,both('hyp','hyp'))),nonzero(k,kPositive))));
const reducedProof=gens([q,k,z],intros(4,factor(q,N,t,noShort)));
lemma('primitive_order_not_reduced',[N,g],[Pr(p),Ord(p,g,N)],NotReduced(p,g,N),reducedProof);
const ReachAll=(p,g,N)=>{const x=v('nonzero');return all(x,impl(lt(0,x),lt(x,p),everyResidue(p,g,N,x)))};
const reachAll=gen(x,intros(2,apply('lucas_all_nonzero_residues',[p,g,N,x],['rfl',nPos,fullPer(g),apply('primitive_order_not_reduced',[N,g]),'hyp','hyp'])));
const finalPrim=(p,N)=>{const g=v('generator');return exists([g],conj(lt(0,g),lt(g,p),Per(p,g,N),NotReduced(p,g,N),ReachAll(p,g,N)))};
lemma('primitive_complete_generator',[N],[Pr(p)],finalPrim(p,N),obtain(g,conj(lt(0,g),lt(g,p),Ord(p,g,N)),apply('primitive_order_bounded',[N]),unpack([lt(0,g),lt(g,p),Ord(p,g,N)],'hyp',witness(g,pack('hyp','hyp',fullPer(g),apply('primitive_order_not_reduced',[N,g]),reachAll)))));
const names=['primitive_complete_generator','lucas_prime_of_period_test'];const fullBundle=conj(...names.map(id=>{const e=entries.get(id);return every(e.xs,e.hs.reduceRight((r,h)=>imp(h,r),e.goal))}));lemma('scope_prime_primitive_complete',[],[],fullBundle,pack(...names.map(id=>use(id))));
import {replace,lower,instantiate,refs} from '../tools/calculus.mjs'
import {mkdirSync,writeFileSync,readFileSync} from 'node:fs'
import assert from 'node:assert/strict'
function freshen(t,env=new Map()){if(env.has(t))return env.get(t);if(Array.isArray(t))return t.map(x=>freshen(x,env));if(t?.op){const x=v(t.x.name),e=new Map(env);e.set(t.x,x);return {...t,x,args:t.args.map((a,i)=>freshen(a,t.positions.includes(i)?e:env))}}return t}
const full=n=>{const e=entries.get(n);return freshen(every(e.xs,impl(...e.hs,e.goal)))};
const orders=['primitive_order_from_period','primitive_order_mul_coprime','primitive_period_power','primitive_prime_power_divisor','primitive_prime_power_proper_divisor','primitive_prime_power_split'];
const euler=['beta_append','euler_totient_all','euler_add_period','euler_multiple_period','euler_power_reduction'];
// The prior Euler bundle includes 4 extra independently checked conclusions.
// Exact full target is read from receipt; project only its Euler theorem.
const actualEuler=JSON.parse(readFileSync('.work/euler-period-checked/task.json'))[1];
const premiseByGroup={};
const bundles={};for(const n of orders)bundles[n]=orders;bundles.euler_totient_all=euler;
const pE=full('euler_totient_all');
const premise=n=>n==='euler_totient_all'?actualEulerObj():bundles[n]?conj(...bundles[n].map(full)):full(n);
const actualEulerObj=()=>{const x=actualEuler;const lift=(t,env=[])=>{if(Array.isArray(t)){if(t[0]==='v')return env[t[1]];if(t[0]==='all'||t[0]==='ex'){const q=v('eulare');return (t[0]==='all'?all:ex)(q,lift(t[1],[q,...env]))}return t.map(a=>lift(a,env))}return t};return lift(x)};
const projection=n=>{if(n==='euler_totient_all'){const f=actualEulerObj();return left(f[2][2],right(f[1]))}if(!bundles[n])return 'hyp';const b=bundles[n],j=b.indexOf(n);let d='hyp';for(let i=0;i<j;i++)d=right(full(b[i]),d);return j===b.length-1?d:left(conj(...b.slice(j+1).map(full)),d)};
assert.deepEqual(lower(premise('euler_totient_all')),actualEuler);assert.deepEqual(lower(full('euler_totient_all')),actualEuler[2][1]);assert.deepEqual(lower(premise('primitive_order_from_period')),JSON.parse(readFileSync('.work/prime-cyclic-orders-checked/task.json'))[1]);assert.deepEqual(lower(premise('scope_prime_root_of_unity_not_all')),JSON.parse(readFileSync('.work/prime-cyclic-rootunity-checked/task.json'))[1]);assert.deepEqual(lower(premise('lucas_prime_of_period_test')),JSON.parse(readFileSync('.work/zmod-lucas-full-checked/task.json'))[1]);
function split(name,cuts){
  const A=[...new Map(cuts.map(c=>{const f=lower(premise(c));return [JSON.stringify(f),f]})).values()], cutset=new Set(cuts), memo=new Map(),rows=new Map();
  const affected=name=>{if(memo.has(name))return memo.get(name);if(!entries.has(name))return false;const r=cutset.has(name)||[...refs(entries.get(name).script)].some(affected);memo.set(name,r);return r};
  const extra=(formula,i)=>i?['all',extra(formula[1],i-1)]:A.reduceRight((b,a)=>['imp',a,b],formula);
  const wrap=(script,i)=>i?['gen',wrap(script[1],i-1)]:A.reduceRight((body,_)=>['intro',body],script);
  const shift=(t,k)=>Array.isArray(t)?(t[0]==='v'?['v',t[1]+k]:t.map(x=>shift(x,k))):t;
  const rewrite=node=>{if(!Array.isArray(node))return node;if(node[0]==='use'&&affected(node[1])){const missing=entries.get(node[1]).xs.length-(node.length-2);if(missing<0)throw Error('too many args');const filled=['use',node[1],...node.slice(2).map(t=>shift(t,missing)),...Array.from({length:missing},(_,i)=>['v',missing-1-i])];let d=A.reduce((body,a)=>['mp',a,body,'hyp'],filled);for(let i=0;i<missing;i++)d=['gen',d];return d}return node.map(rewrite)};
  function visit(n){if(rows.has(n)||!entries.has(n))return;const e=entries.get(n);let f=e.formula,d=e.script;if(cutset.has(n)){const ys=e.xs.map(x=>v('formal_'+x.name));const map=new Map(e.xs.map((x,i)=>[x,ys[i]]));const core=replace(impl(...e.hs,e.goal),map);d=lower(gens(e.xs,intros(A.length,instantiate(ys,core,e.xs,projection(n)))));f=extra(f,e.xs.length)}else{for(const r of refs(d))visit(r);if(affected(n)){f=extra(f,e.xs.length);d=wrap(rewrite(d),e.xs.length)}}rows.set(n,[n,f,d])}
  visit(name);const [_,goal,root]=rows.get(name);rows.delete(name);return ['pa',goal,['library',[...rows.values()],root]]
}
const wraps=['primitive_flt_period','primitive_order_prime_power','scope_prime_primitive_unbounded','lucas_all_nonzero_residues'];for(const id of wraps)lemma('block_'+id,[],[],full(id),use(id));
const configs=[
['flt','block_primitive_flt_period',['euler_totient_all'],['euler_totient_all']],
['pp','block_primitive_order_prime_power',['scope_prime_root_of_unity_not_all','primitive_flt_period','primitive_order_from_period','primitive_period_power','primitive_prime_power_proper_divisor'],['scope_prime_root_of_unity_not_all','primitive_flt_period','primitive_order_from_period']],
['all','block_scope_prime_primitive_unbounded',['primitive_order_prime_power','primitive_order_mul_coprime','primitive_prime_power_split'],['primitive_order_prime_power','primitive_order_mul_coprime']],
['reach','block_lucas_all_nonzero_residues',[],[]],
['terminal','scope_prime_primitive_complete',['scope_prime_primitive_unbounded','lucas_all_nonzero_residues','lucas_prime_of_period_test'],['scope_prime_primitive_unbounded','lucas_all_nonzero_residues','lucas_prime_of_period_test']]
];
const dir='.work/prime-cyclic-split-small-inputs';mkdirSync(dir,{recursive:true});for(const [key,name,cuts,components] of configs){const proof=cuts.length?split(name,cuts):request(name),task=['pa',proof[1],'?'];writeFileSync(dir+'/'+key+'.task.json',JSON.stringify(task)+'\n');writeFileSync(dir+'/'+key+'.proof.json',JSON.stringify(proof)+'\n');writeFileSync(dir+'/'+key+'.cuts.json',JSON.stringify(components.map(c=>[c,lower(premise(c))]))+'\n');let target=proof[1];for(const c of components)target=target[2];assert.deepEqual(target,key==='terminal'?JSON.parse(readFileSync('.work/prime-cyclic-complete-draft.json'))[1]:lower(full(wraps[configs.findIndex(x=>x[0]===key)])));console.log('component',key,JSON.stringify(proof).length)}
