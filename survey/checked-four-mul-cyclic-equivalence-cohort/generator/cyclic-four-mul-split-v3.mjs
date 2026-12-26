import '../tools/proofs.mjs'
import './cyclic-four-mul-helpers.mjs'
import {entries,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,ap,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr,request} from '../tools/calculus.mjs'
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
assert.deepEqual(lower(premise('euler_totient_all')),actualEuler);assert.deepEqual(lower(full('euler_totient_all')),actualEuler[2][1]);assert.deepEqual(lower(premise('primitive_order_from_period')),JSON.parse(readFileSync('.work/prime-cyclic-orders-checked/task.json'))[1]);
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
const wraps=['cyclic_multiple_eight_three','cyclic_three_involution_obstruction','scope_cyclic_multiple_eight_obstruction','scope_cyclic_four_mul_obstruction'];for(const id of wraps)lemma('block_'+id,[],[],full(id),use(id))
const configs=[
 ['three8','block_cyclic_multiple_eight_three',[],[]],
 ['generic','block_cyclic_three_involution_obstruction',['cyclic_unit_has_order','cyclic_reached_involutions_equal'],['cyclic_unit_has_order','cyclic_reached_involutions_equal']],
 ['eight','block_scope_cyclic_multiple_eight_obstruction',['cyclic_three_involution_obstruction','cyclic_multiple_eight_three'],['cyclic_three_involution_obstruction','cyclic_multiple_eight_three']],
 ['fourneg','block_scope_cyclic_four_mul_obstruction',['scope_cyclic_product_obstruction','scope_cyclic_multiple_eight_obstruction'],['scope_cyclic_product_obstruction','scope_cyclic_multiple_eight_obstruction']]
]
const dir='.work/cyclic-four-mul-split-inputs';mkdirSync(dir,{recursive:true});
for(const [key,name,cuts,components] of configs){const proof=cuts.length?split(name,cuts):request(name),task=['pa',proof[1],'?'];writeFileSync(dir+'/'+key+'.task.json',JSON.stringify(task)+'\n');writeFileSync(dir+'/'+key+'.proof.json',JSON.stringify(proof)+'\n');writeFileSync(dir+'/'+key+'.cuts.json',JSON.stringify(components.map(c=>[c,lower(premise(c))]))+'\n');let target=proof[1];for(const c of components)target=target[2];assert.deepEqual(target,lower(full(name.replace(/^block_/,''))));console.log('component',key,JSON.stringify(proof).length)}
const proof=request('scope_cyclic_four_mul_terminal'),task=['pa',proof[1],'?'];writeFileSync(dir+'/terminal.task.json',JSON.stringify(task)+'\n');writeFileSync(dir+'/terminal.proof.json',JSON.stringify(proof)+'\n');let f=proof[1];for(const prior of [JSON.parse(readFileSync('.work/zmod-cyclic-zero-checked/task.json'))[1],JSON.parse(readFileSync('.work/zmod-cyclic-fixed-checked/task.json'))[1],lower(full('scope_cyclic_four_mul_obstruction'))]){assert.equal(f[0],'imp');assert.deepEqual(f[1],prior);f=f[2]}writeFileSync(dir+'/original-full-target.json',JSON.stringify(f)+'\n');console.log('terminal',JSON.stringify(proof).length)
