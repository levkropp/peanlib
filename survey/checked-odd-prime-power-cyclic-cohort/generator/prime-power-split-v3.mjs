import '../tools/proofs.mjs'
import './prime-cyclic-complete-helpers.mjs'
import './prime-power-order-helpers.mjs'
import './prime-power-euler-helpers.mjs'
import './prime-power-rank-helpers.mjs'
import {OrderExists,cpPowGoal,finalPrim,NotReduced,ReachAll} from './prime-cyclic-complete-helpers.mjs'
import {Ord,ordPer,ordDvd,positiveOrd} from './prime-cyclic-orders-helpers.mjs'
import {Per,openPer,multPeriod} from './prime-cyclic-period-helpers.mjs'
import {pc} from './prime-cyclic-powercong-helpers.mjs'
import {reach} from './prime-power-rank-helpers.mjs'
import {entries,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,ap,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr,request,pack} from '../tools/calculus.mjs'
import {zero,refl,strict,ne,posSucc,change,ltLe,leLt,weaken,succLe,unsucc,conflict,eqLE,fromEq,timesLt,posMul,prev,notLt} from '../tools/order.mjs'
import {power as P,modEq as M,coprime as C,totient as Tot,sub as Sub} from '../tools/graphs.mjs'
import {prime as Pr,divides as dvd,entry} from '../tools/sequence.mjs'
import {iff,forward,reverse,pos,factor,dvdLE} from '../tools/divisibility.mjs'
import {readPower,samePower} from '../tools/recursion.mjs'
import {sumPower,zeroPower,stepPower,peelPower,onePower} from '../tools/power.mjs'
import {sameMod,msym,mtrans,changeM} from '../tools/modular.mjs'
import {primeSplit,primeC,bound,nonzero,primeNz,nonunit} from '../tools/prime.mjs'
import {commonOne,selfDvd,dividesThrough} from '../tools/euclid.mjs'
import {readR,remBound,sameRemainder} from '../tools/mod-order.mjs'
import {moveC,flipC} from '../tools/coprime.mjs'
import {powPos} from '../tools/fact.mjs'
import {cancelCoprime,gcdOne,factorLeft,factorRight} from '../tools/scaling.mjs'
import {timesT} from '../tools/totient-period.mjs'
import {phiPrime} from '../tools/totient-prime.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
const [N,n,Q,m,r,z,w,x,y,g,b,a,t,k,d,u,v0,c,res,inv,G,H]=vars('N exp Q mod prev power y x y g b a order k d u v c res inv G H');
const p=s(N);
const nPos=unsucc(1,N,bound(p));
const Qpos=(n,Q)=>powPos(p,n,Q,weaken(1,p,bound(p)),'hyp');
const TotPow=(N,n)=>{const [Q,m]=vars('power modulus');return every([Q,m],impl(P(s(N),n,Q),P(s(N),s(n),m),Tot(m,mul(Q,N))))};
const totBase=gens([Q,m],intros(2,have(eq(Q,1),zeroPower(p,Q),have(eq(m,p),samePower(p,1,m,p,'hyp',onePower(p)),change(f=>Tot(m,f),N,mul(Q,N),sym(rw(Q,1,'hyp')),change(f=>Tot(f,N),p,m,sym(),phiPrime(p,N,'hyp','rfl')))))));
const [Q0,M0]=vars('prior power prior modulus');
const priorTot=invoke([Q0,M0],[P(p,n,Q0),P(p,s(n),M0)],Tot(M0,mul(Q0,N)),[r,Q]);
const nextTot=gens([Q,m],intros(2,peelPower(p,n,Q,r,have(Tot(Q,mul(r,N)),priorTot,have(eq(m,mul(p,Q)),via(mul(Q,p),samePower(p,s(s(n)),m,mul(Q,p),'hyp',stepPower(p,s(n),Q)),'ring'),change(f=>Tot(m,f),mul(p,mul(r,N)),mul(Q,N),sym(congr(u,mul(u,N),Q,mul(r,p)) /* replace ring below */),
  change(f=>Tot(f,mul(p,mul(r,N))),mul(p,Q),m,sym(),timesT(p,Q,mul(r,N),witness(r,via(mul(r,p),'ring',sym())),'hyp'))))))));
const newEq=via(mul(mul(r,p),N),congr(u,mul(u,N),Q,mul(r,p)),'ring');
const nextTotFixed=gens([Q,m],intros(2,peelPower(p,n,Q,r,have(Tot(Q,mul(r,N)),priorTot,have(eq(m,mul(p,Q)),via(mul(Q,p),samePower(p,s(s(n)),m,mul(Q,p),'hyp',stepPower(p,s(n),Q)),'ring'),change(f=>Tot(m,f),mul(p,mul(r,N)),mul(Q,N),sym(newEq),
  change(f=>Tot(f,mul(p,mul(r,N))),mul(p,Q),m,sym(),timesT(p,Q,mul(r,N),witness(r,via(mul(r,p),'ring',sym())),'hyp'))))))));
lemma('odd_power_totient',[N],[Pr(p)],all(n,TotPow(N,n)),induct(n,totBase,nextTotFixed));
const totCert=(N,n,Q,m)=>{const [i,a,b]=vars('exp power modulus');return invoke([a,b],[P(p,n,a),P(p,s(n),b)],Tot(b,mul(a,N)),[Q,m],[],spec(i,TotPow(N,i),n,apply('odd_power_totient',[N])))};
const primePredC=primeC(p,N,'hyp',intro(conflict(N,p,refl(p),dvdLE(p,N,'hyp',nonzero(N,nPos)))));
const powCP=(a,n,Q,cp)=>{const [i,u]=vars('exp val');return flipC(a,Q,invoke([u],[P(p,n,u)],C(a,u),[Q],['hyp'],spec(i,cpPowGoal(a,p,i),n,apply('primitive_coprime_power',[a,p],[cp]))))};
const copPrimePower=powCP(N,n,Q,flipC(p,N,primePredC));
const copNQ=flipC(Q,N,copPrimePower);
const mC=(g)=>powCP(g,s(n),m,flipC(p,g,apply('lucas_power_coprime',[p,g,N,1,g],[ordPer(p,g,N,N,'hyp',selfDvd(N)),nPos,onePower(g)])));
const t0=mul(Q,N);
const mPer=readPower(g,t0,z,witness(z,both('hyp',apply('euler_totient_all',[m,g,t0,z],[mC(g),totCert(N,n,Q,m),'hyp']))));
const bPer=reverse(Per(m,b,N),Per(m,g,mul(Q,N)),apply('primitive_period_power',[m,g,Q,b,N]),mPer);
const qDvdM=apply('power_dvd_of_le',[p,1,s(n),p,m],[succLe(0,n,zero(n)),onePower(p),'hyp']);
const reducePer=(m,p,a,k,h)=>openPer(m,a,k,z,witness(z,both('hyp',apply('nat_mod_eq_of_dvd',[p,m,z,1],[qDvdM,'hyp']))),h);
const bOrdForward=cancelCoprime(N,k,Q,change(f=>dvd(N,f),mul(Q,k),mul(k,Q),'ring',ordDvd(p,g,N,mul(Q,k),'hyp',forward(Per(p,b,k),Per(p,g,mul(Q,k)),apply('primitive_period_power',[p,g,Q,b,k]),reducePer(m,p,b,k,'hyp')))),copNQ);
const bOrdBack=factor(N,k,d,change(f=>Per(m,b,f),mul(N,d),k,'hyp',multPeriod(m,b,N,d,bPer)));
const bOrd=both(nPos,gen(k,both(intro(bOrdForward),intro(bOrdBack))));
const aOrd=apply('scope_odd_prime_power_order',[p,n,Q,m]);
const combOrd=apply('primitive_order_mul_coprime',[m,s(p),b,Q,N],[aOrd,bOrd,copPrimePower]);
const fullGenFields=[lt(0,g),lt(g,p),Per(p,g,N),NotReduced(p,g,N),ReachAll(p,g,N)];
const ordD=v("primitive least order");
const GenDvd=ordDvd(p,g,ordD,N,'hyp','hyp');
const GenOrdEq=cases(eq(ordD,N),eq(ordD,N),'hyp',absurd(mp(Per(p,g,ordD),apply('lucas_no_small_period',[p,g,N,ordD],['hyp','hyp',positiveOrd(p,g,ordD),strict(ordD,N,dvdLE(ordD,N,GenDvd,nonzero(N,nPos)),'hyp')]),ordPer(p,g,ordD,ordD,'hyp',selfDvd(ordD)))));
const fromPrimitive=obtain(ordD,Ord(p,g,ordD),apply('primitive_order_from_period',[p,g,N],[nPos,'hyp']),have(eq(ordD,N),GenOrdEq,have(Ord(p,g,N),change(f=>Ord(p,g,f),ordD,N,'hyp','hyp'),readPower(g,Q,b,witness(mul(s(p),b),combOrd)))));
const finalOrd=obtain(g,conj(...fullGenFields),apply('primitive_complete_generator',[N]),unpack(fullGenFields,'hyp',fromPrimitive));
lemma('odd_power_has_totient_order',[N,n,Q,m],[Pr(p),le(3,p),P(p,n,Q),P(p,s(n),m)],ex(g,Ord(m,g,t0)),finalOrd);
const U=(m,g,h)=>conj(lt(g,m),lt(h,m),M(m,mul(g,h),1));
const ux=(m,x,y,p)=>left(conj(lt(y,m),M(m,mul(x,y),1)),p),um=(m,x,y,p)=>right(lt(y,m),right(lt(x,m),p));
const Gen=(m,g,h)=>every([x,y],imp(U(m,x,y),exists([k,z],conj(lt(k,m),P(g,k,z),M(m,z,x)))));
const Cyc=(m)=>{const [g,h,x,y,k,z]=vars('gen inv val valInv exp pow');return exists([g,h],and(U(m,g,h),every([x,y],imp(U(m,x,y),exists([k,z],conj(lt(k,m),P(g,k,z),M(m,z,x)))))))};
const tPos=posMul(Q,N,Qpos(n,Q),nPos);
const mPos=powPos(p,s(n),m,weaken(1,p,bound(p)),'hyp');
const gC=apply('lucas_power_coprime',[m,g,t0,1,g],[ordPer(m,g,t0,t0,'hyp',selfDvd(t0)),tPos,onePower(g)]);
const resC=moveC(m,g,res,msym(m,res,g,sameRemainder(g,m,res)),flipC(m,g,gC));
const invSol=apply('solve_linear_congruence',[res,m,1,1],[gcdOne(res,m,resC),selfDvd(1),mPos]);
const targetC=flipC(x,m,apply('nat_coprime_of_mul_mod_eq_one',[y,x,m],[um(m,x,y,'hyp')]));
const reachG=apply('scope_primitive_totient_order_reaches',[m,g,t0,x],[mPos,totCert(N,n,Q,m),'hyp',ux(m,x,y,'hyp'),targetC]);
const reachRes=obtainAll([k,z],conj(lt(k,t0),P(g,k,z),M(m,z,x)),reachG,unpack([lt(k,t0),P(g,k,z),M(m,z,x)],'hyp',
  readPower(res,k,w,witnesses([k,w],pack(ltLe(k,t0,m,'hyp',apply('nat_totient_le',[m,t0],[totCert(N,n,Q,m)])),'hyp',mtrans(m,w,z,x,pc(m,res,g,k,w,z,sameRemainder(g,m,res),'hyp','hyp'),'hyp'))))));
const cycpow=obtain(g,Ord(m,g,t0),apply('odd_power_has_totient_order',[N,n,Q,m]),readR(g,m,res,obtain(inv,and(lt(inv,m),M(m,mul(res,inv),1)),invSol,
  unpack([lt(inv,m),M(m,mul(res,inv),1)],'hyp',witnesses([res,inv],both(pack(remBound(g,m,res,mPos),'hyp','hyp'),gens([x,y],intro(reachRes))))))));
lemma('odd_power_cyclic_positive',[N,n,Q,m],[Pr(p),le(3,p),P(p,n,Q),P(p,s(n),m)],Cyc(m),cycpow);
const triv= witnesses([0,0],both(pack(posSucc(0),posSucc(0),use('nat_mod_eq_one',mul(0,0),1)),gens([x,y],intro(witnesses([0,1],pack(posSucc(0),use('power_start',0),use('nat_mod_eq_one',1,x)))))));
lemma('odd_power_cyclic_one',[],[],Cyc(1),triv);
const exponentNZ=obtain(n,eq(t,s(n)),prev(t),readPower(p,n,Q,change(f=>Cyc(f),m,m,'rfl',apply('odd_power_cyclic_positive',[N,n,Q,m],['hyp','hyp','hyp',change(f=>P(p,f,m),t,s(n),'hyp','hyp')]))));
lemma('scope_odd_prime_power_cyclic',[N,t,m],[Pr(p),le(3,p),P(p,t,m)],Cyc(m),cases(Cyc(m),eq(t,0),change(f=>Cyc(f),1,m,sym(zeroPower(p,m,change(f=>P(p,f,m),t,0,'hyp','hyp'))),use('odd_power_cyclic_one')),exponentNZ));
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
const bundles={};for(const n of orders)bundles[n]=orders;bundles.euler_totient_all=euler;bundles.primitive_complete_generator=['primitive_complete_generator','lucas_prime_of_period_test'];
const pE=full('euler_totient_all');
const premise=n=>n==='euler_totient_all'?actualEulerObj():bundles[n]?conj(...bundles[n].map(full)):full(n);
const actualEulerObj=()=>{const x=actualEuler;const lift=(t,env=[])=>{if(Array.isArray(t)){if(t[0]==='v')return env[t[1]];if(t[0]==='all'||t[0]==='ex'){const q=v('eulare');return (t[0]==='all'?all:ex)(q,lift(t[1],[q,...env]))}return t.map(a=>lift(a,env))}return t};return lift(x)};
const projection=n=>{if(n==='euler_totient_all'){const f=actualEulerObj();return left(f[2][2],right(f[1]))}if(!bundles[n])return 'hyp';const b=bundles[n],j=b.indexOf(n);let d='hyp';for(let i=0;i<j;i++)d=right(full(b[i]),d);return j===b.length-1?d:left(conj(...b.slice(j+1).map(full)),d)};
assert.deepEqual(lower(premise('euler_totient_all')),actualEuler);assert.deepEqual(lower(full('euler_totient_all')),actualEuler[2][1]);assert.deepEqual(lower(premise('primitive_order_from_period')),JSON.parse(readFileSync('.work/prime-cyclic-orders-checked/task.json'))[1]);assert.deepEqual(lower(premise('scope_prime_root_of_unity_not_all')),JSON.parse(readFileSync('.work/prime-cyclic-rootunity-checked/task.json'))[1]);assert.deepEqual(lower(premise('lucas_prime_of_period_test')),JSON.parse(readFileSync('.work/zmod-lucas-full-checked/task.json'))[1]);assert.deepEqual(lower(premise('primitive_complete_generator')),JSON.parse(readFileSync('.work/prime-cyclic-complete-draft.json'))[1]);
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
const wraps=['scope_flt_term_pascal','scope_flt_prefix_pascal','scope_flt_sum_power','scope_one_add_prime_binomial_lift','scope_odd_prime_power_order','scope_primitive_totient_order_reaches','odd_power_has_totient_order'];for(const id of [...wraps,'scope_odd_prime_power_cyclic','choose_unique','choose_pascal','nat_choose_succ_succ','coprime_count_mono','primitive_coprime_rank_bound','primitive_coprime_rank_inj','primitive_order_power_inj','finite_injective_surjective','odd_power_totient','lucas_no_small_period','lucas_power_coprime','totient_new_prime','coprime_count_of_dvd','coprime_count_multiple'])lemma('block_'+id,[],[],full(id),use(id));
const configs=[
['unique','block_choose_unique',[],[]],
['pascal','block_choose_pascal',['choose_unique'],['choose_unique']],
['choose','block_nat_choose_succ_succ',['choose_pascal','choose_unique'],['choose_pascal','choose_unique']],
['term','block_scope_flt_term_pascal',['nat_choose_succ_succ'],['nat_choose_succ_succ']],
['prefix','block_scope_flt_prefix_pascal',['scope_flt_term_pascal'],['scope_flt_term_pascal']],
['power','block_scope_flt_sum_power',['scope_flt_prefix_pascal'],['scope_flt_prefix_pascal']],
['lift','block_scope_one_add_prime_binomial_lift',['scope_flt_sum_power'],['scope_flt_sum_power']],
['order','block_scope_odd_prime_power_order',['scope_one_add_prime_binomial_lift','primitive_order_from_period','primitive_prime_power_proper_divisor'],['scope_one_add_prime_binomial_lift','primitive_order_from_period']],
['rankmono','block_coprime_count_mono',[],[]],
['rankbound','block_primitive_coprime_rank_bound',['coprime_count_mono'],['coprime_count_mono']],
['rankinj','block_primitive_coprime_rank_inj',['coprime_count_mono'],['coprime_count_mono']],
['rankorder','block_primitive_order_power_inj',[],[]],
['rankfinite','block_finite_injective_surjective',[],[]],
['rank','block_scope_primitive_totient_order_reaches',['primitive_coprime_rank_bound','primitive_coprime_rank_inj','primitive_order_power_inj','finite_injective_surjective'],['primitive_coprime_rank_bound','primitive_coprime_rank_inj','primitive_order_power_inj','finite_injective_surjective']],
['totientprime','block_totient_new_prime',[],[]],
['countdvd','block_coprime_count_of_dvd',[],[]],
['countmultiple','block_coprime_count_multiple',[],[]],
['totientval','block_odd_power_totient',['totient_new_prime','coprime_count_of_dvd','coprime_count_multiple'],['totient_new_prime','coprime_count_of_dvd','coprime_count_multiple']],
['ordnosmall','block_lucas_no_small_period',[],[]],
['cpower','block_lucas_power_coprime',[],[]],
['totient','block_odd_power_has_totient_order',['primitive_complete_generator','euler_totient_all','scope_odd_prime_power_order','primitive_order_from_period','primitive_order_mul_coprime','primitive_period_power','odd_power_totient','lucas_no_small_period','lucas_power_coprime'],['primitive_complete_generator','euler_totient_all','scope_odd_prime_power_order','primitive_order_from_period','odd_power_totient','lucas_no_small_period','lucas_power_coprime']],
['terminal','block_scope_odd_prime_power_cyclic',['odd_power_has_totient_order','scope_primitive_totient_order_reaches','odd_power_totient','lucas_power_coprime'],['odd_power_has_totient_order','scope_primitive_totient_order_reaches','odd_power_totient','lucas_power_coprime']]
];
const dir='.work/prime-power-split-inputs';mkdirSync(dir,{recursive:true});for(const [key,name,cuts,components] of configs){if(process.argv.length>2&&!process.argv.slice(2).includes(key))continue;const proof=cuts.length?split(name,cuts):request(name),task=['pa',proof[1],'?'];writeFileSync(dir+'/'+key+'.task.json',JSON.stringify(task)+'\n');writeFileSync(dir+'/'+key+'.proof.json',JSON.stringify(proof)+'\n');writeFileSync(dir+'/'+key+'.cuts.json',JSON.stringify(components.map(c=>[c,lower(premise(c))]))+'\n');let target=proof[1];for(const c of components)target=target[2];assert.deepEqual(target,key==='terminal'?JSON.parse(readFileSync('.work/prime-power-cyclic-bounded-v2-draft.json'))[1]:lower(full(name.replace(/^block_/,''))));console.log('component',key,JSON.stringify(proof).length)}
