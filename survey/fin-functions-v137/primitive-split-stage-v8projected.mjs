// Split a full PA proof into closed implication lemmas over exact predecessor
// formulas. Each component retains ordinary released checker + stock replay.
import './primitive-final-stage-projref.mjs';
import {entries,every,impl,conj,pack,lemma,use,replace,lower,instantiate,refs,v,gens,intros,left,right,request} from '../../tools/calculus.mjs';
import {json,here,line,sha} from '../../tools/environment.mjs';
import {mkdirSync,writeFileSync} from 'node:fs';
import assert from 'node:assert/strict';
const end='primitive_prime_progression_host_bundle';const host=['power_total','factorial_total','primitive_prime_progression_bounded'];
function freshen(t,env=new Map()){if(env.has(t))return env.get(t);if(Array.isArray(t))return t.map(x=>freshen(x,env));if(t?.op){const x=v(t.x.name),e=new Map(env);e.set(t.x,x);return {...t,x,args:t.args.map((a,i)=>freshen(a,t.positions.includes(i)?e:env))}}return t} function full(n){const e=entries.get(n);return freshen(every(e.xs,impl(...e.hs,e.goal)))}
lemma(end,[],[],conj(...host.map(full)),pack(...host.map(n=>use(n))));
const pa=json('pa.json'),known=new Set(pa.map(e=>e[0]));
const base='.work/primitive-progress-split-inputs-v8projected';mkdirSync(here(base),{recursive:true});
const prior='.work/primitive-progression-stage/';
const ext={history:{id:'primitive_dp_history_access_bundle_44e5e4f5439013f2',names:['primitive_dp_history_total','primitive_dp_trace_cell_total','primitive_dp_tuple_cell_unique','primitive_dp_trace_base_value','primitive_dp_trace_step_value']},growth:{id:'primitive_dp_even_product_strict_292b9552caf2c0bd',names:['primitive_dp_even_product_strict']},primepower:{id:'primitive_exponent_preserves_prime_power_6fd0d7615b1b7cba',names:['primitive_exponent_preserves_prime_power']},order:{id:'primitive_full_order_progression_7572cf3aad0f10d9',names:['primitive_full_order_progression']},periodexcludes:{id:'primitive_positive_period_excludes_base_0f17629f6fadd863',names:['primitive_positive_period_excludes_base']},perioddiff:{id:'primitive_period_dvd_difference_3bd6aeef77e9ace0',names:['primitive_period_dvd_difference']}};
const blocks={productbounds:'primitive_dp_product_bounds',leafvaluation:'primitive_dp_leaf_valuation_eq',valmul:'primitive_val_eq_mul',cellunique:'primitive_dp_cell_unique',projbase:'primitive_proj_base',projstep:'primitive_proj_step',projpos:'primitive_proj_pos',projscalebase:'primitive_projected_scale_base',projscalestep:'primitive_projected_scale_step',projscale:'primitive_projected_valuation_scale',scale:'primitive_dp_valuation_scale',cancelatq:'primitive_cancel_at_q',cancelafterq:'primitive_cancel_after_q',cancelbase:'primitive_cancel_base',cancelstep:'primitive_cancel_step',cancel:'primitive_dp_valuation_cancel',factorperiod:'primitive_dp_factor_period',factorization:'scope_factorization_scalar_ext_direct',existence:'primitive_full_order_exists_bounded',bounded:'primitive_prime_progression_bounded',terminal:end};
const groupBy=new Map();const groups=new Map();
for(const [key,r]of Object.entries(ext)){const f=r.names.length===1?full(r.names[0]):conj(...r.names.map(full));assert.deepEqual(lower(f),json(prior+r.id+'/task.json')[1]);groups.set(key,{...r,f});for(const n of r.names)groupBy.set(n,key)}
for(const[key,n]of Object.entries(blocks)){groups.set(key,{names:[n],f:full(n)});groupBy.set(n,key)}
// Choose only the exact relevant dependency cuts found before crossing another cut.
function actualCuts(goal){const keys=new Set(),seen=new Set();const walk=n=>{if(seen.has(n)||known.has(n)||!entries.has(n))return;seen.add(n);if(n!==goal&&groupBy.has(n)){keys.add(groupBy.get(n));return}for(const r of refs(entries.get(n).script))walk(r)};walk(goal);return [...keys]}
const shift=(t,k)=>Array.isArray(t)?(t[0]==='v'?['v',t[1]+k]:t.map(x=>shift(x,k))):t;
function split(name,keys){const A=keys.map(k=>lower(groups.get(k).f)), cutset=new Set(keys.flatMap(k=>groups.get(k).names)),memo=new Map(),rows=new Map();
 const reqs=n=>{if(known.has(n)||!entries.has(n))return [];if(memo.has(n))return memo.get(n);const r=cutset.has(n)?[groupBy.get(n)]:[...new Set([...refs(entries.get(n).script)].flatMap(reqs))];const ordered=keys.filter(k=>r.includes(k));memo.set(n,ordered);return ordered}; const aa=n=>reqs(n).map(k=>lower(groups.get(k).f));const affected=n=>aa(n).length>0;
 const extra=(formula,i,A)=>i?['all',extra(formula[1],i-1,A)]:A.reduceRight((b,a)=>['imp',a,b],formula);
 const wrap=(script,i,A)=>i?['gen',wrap(script[1],i-1,A)]:A.reduceRight((body,_)=>['intro',body],script);
 const rewrite=node=>{if(!Array.isArray(node))return node;if(node[0]==='use'&&affected(node[1])){const missing=entries.get(node[1]).xs.length-(node.length-2);if(missing<0)throw Error('too many args');const filled=['use',node[1],...node.slice(2).map(t=>shift(t,missing)),...Array.from({length:missing},(_,i)=>['v',missing-1-i])];let d=aa(node[1]).reduce((body,a)=>['mp',a,body,'hyp'],filled);for(let i=0;i<missing;i++)d=['gen',d];return d}return node.map(rewrite)};
 function projection(n){const g=groups.get(groupBy.get(n)),j=g.names.indexOf(n);let d='hyp';for(let i=0;i<j;i++)d=right(full(g.names[i]),d);return j===g.names.length-1?d:left(conj(...g.names.slice(j+1).map(full)),d)}
 function visit(n){if(rows.has(n)||known.has(n)||!entries.has(n))return;const e=entries.get(n);let f=e.formula,d=e.script;if(cutset.has(n)){const ys=e.xs.map(x=>v('formal_'+x.name));const map=new Map(e.xs.map((x,i)=>[x,ys[i]]));const core=replace(impl(...e.hs,e.goal),map);d=lower(gens(e.xs,intros(aa(n).length,instantiate(ys,core,e.xs,projection(n)))));f=extra(f,e.xs.length,aa(n))}else{for(const r of refs(d))visit(r);if(affected(n)){f=extra(f,e.xs.length,aa(n));d=wrap(rewrite(d),e.xs.length,aa(n))}}rows.set(n,[n,f,d])}
 visit(name);const [_,goal,root]=rows.get(name);rows.delete(name);return ['pa',goal,['library',[...rows.values()],root]]}
const manifest={external:ext,components:{}};
// A wrapper makes dependencies outside the quantified closure of each full formula.
for(const[key,name]of Object.entries(blocks)){const target='split_'+key;lemma(target,[],[],full(name),use(name));const keys=actualCuts(name);const proof=split(target,keys),task=['pa',proof[1],'?'];let f=task[1];for(const dep of keys){assert.deepEqual(f[1],lower(groups.get(dep).f));f=f[2]}assert.deepEqual(f,lower(full(name)));writeFileSync(here(base+'/'+key+'.task.json'),line(task));writeFileSync(here(base+'/'+key+'.proof.json'),line(proof));manifest.components[key]={name,cuts:keys,taskSHA256:sha(line(task)),proofSHA256:sha(line(proof)),conclusion:f};console.log(key,keys.join(','),JSON.stringify(proof).length)}
writeFileSync(here(base+'/manifest.json'),JSON.stringify(manifest,null,2)+'\n');





