// Split a full PA proof into closed implication lemmas over exact predecessor
// formulas. Each component retains ordinary released checker + stock replay.
import './siegel-collision-helpers-v2.mjs';
import {entries,every,impl,conj,pack,lemma,use,replace,lower,instantiate,refs,v,gens,intros,left,right,request} from '../../../tools/calculus.mjs';
import {json,here,line,sha} from '../../../tools/environment.mjs';
import {mkdirSync,writeFileSync} from 'node:fs';
import assert from 'node:assert/strict';
function freshen(t,env=new Map()){if(env.has(t))return env.get(t);if(Array.isArray(t))return t.map(x=>freshen(x,env));if(t?.op){const x=v(t.x.name),e=new Map(env);e.set(t.x,x);return {...t,x,args:t.args.map((a,i)=>freshen(a,t.positions.includes(i)?e:env))}}return t} function full(n){const e=entries.get(n);return freshen(every(e.xs,impl(...e.hs,e.goal)))}
const known=new Set();
const base='.work/siegel-split-reproduce-v2';mkdirSync(base,{recursive:true});
const ext={};
const blocks={append:'beta_append',power:'power_total',division:'division_unique',finite:'finite_injection_size',radixextend:'siegel_radix_extend',radixrelabel:'siegel_radix_relabel_digits',radixrestrict:'siegel_radix_restrict',radixencode:'siegel_radix_encode_total',radixbound:'siegel_radix_bound',radixdecode:'siegel_radix_decode_total',radixvalue:'siegel_radix_same_value',radixdigits:'siegel_radix_same_digits',radixdigitbound:'siegel_radix_digits_bounded',rowtermtotal:'siegel_row_term_total',rowtermunique:'siegel_row_term_unique',rowsumtotal:'siegel_row_sum_total',rowsumbound:'siegel_row_sum_bound',rootsearch:'siegel_root_search',roottotal:'siegel_integer_root_total',countbound:'siegel_counting_inequality',imagetotal:'siegel_image_total',imagetab:'siegel_image_tabulate',imagemap:'siegel_image_map_total',imagepigeon:'siegel_image_pigeonhole',imagecollision:'siegel_image_collision',collisionextract:'siegel_collision_extract',collision:'siegel_collision_exists',terminal:'siegel_matrix_kernel_bound'};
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
 const lift=(t,k,depth=0)=>Array.isArray(t)?(t[0]==='v'?['v',t[1]>=depth?t[1]+k:t[1]]:(t[0]==='all'||t[0]==='ex')?[t[0],lift(t[1],k,depth+1)]:t.map(a=>lift(a,k,depth))):t;
 const subst0=(t,u,depth=0)=>Array.isArray(t)?(t[0]==='v'?(t[1]===depth?lift(u,depth):['v',t[1]>depth?t[1]-1:t[1]]):(t[0]==='all'||t[0]==='ex')?[t[0],subst0(t[1],u,depth+1)]:t.map(a=>subst0(a,u,depth))):t;
 const rewrite=node=>{if(!Array.isArray(node))return node;if(node[0]==='use'&&affected(node[1])){const row=entries.get(node[1]), n=row.xs.length, args=node.slice(2), extra=args.slice(n), missing=Math.max(0,n-args.length), filledArgs=[...args.slice(0,n).map(t=>shift(t,missing)),...Array.from({length:missing},(_,i)=>['v',missing-1-i])];const filled=['use',node[1],...filledArgs];let d=aa(node[1]).reduce((body,a)=>['mp',a,body,'hyp'],filled);if(extra.length){let f=row.formula;for(const t of filledArgs){assert.equal(f[0],'all');f=subst0(f[1],t)}for(const t of extra){assert.equal(f[0],'all',node[1]);d=['spec',f[1],t,d];f=subst0(f[1],t)}}for(let i=0;i<missing;i++)d=['gen',d];return d}return node.map(rewrite)};
 function projection(n){const g=groups.get(groupBy.get(n)),j=g.names.indexOf(n);let d='hyp';for(let i=0;i<j;i++)d=right(full(g.names[i]),d);return j===g.names.length-1?d:left(conj(...g.names.slice(j+1).map(full)),d)}
 function visit(n){if(rows.has(n)||known.has(n)||!entries.has(n))return;const e=entries.get(n);let f=e.formula,d=e.script;if(cutset.has(n)){const ys=e.xs.map(x=>v('formal_'+x.name));const map=new Map(e.xs.map((x,i)=>[x,ys[i]]));const core=replace(impl(...e.hs,e.goal),map);d=lower(gens(e.xs,intros(aa(n).length,instantiate(ys,core,e.xs,projection(n)))));f=extra(f,e.xs.length,aa(n))}else{for(const r of refs(d))visit(r);if(affected(n)){f=extra(f,e.xs.length,aa(n));d=wrap(rewrite(d),e.xs.length,aa(n))}}rows.set(n,[n,f,d])}
 visit(name);const [_,goal,root]=rows.get(name);rows.delete(name);return ['pa',goal,['library',[...rows.values()],root]]}
const manifest={external:ext,components:{}};
// A wrapper makes dependencies outside the quantified closure of each full formula.
for(const[key,name]of Object.entries(blocks)){const target='split_'+key;lemma(target,[],[],full(name),use(name));const keys=actualCuts(name);const proof=split(target,keys),task=['pa',proof[1],'?'];let f=task[1];for(const dep of keys){assert.deepEqual(f[1],lower(groups.get(dep).f));f=f[2]}assert.deepEqual(f,lower(full(name)));writeFileSync(base+'/'+key+'.task.json',line(task));writeFileSync(base+'/'+key+'.proof.json',line(proof));manifest.components[key]={name,cuts:keys,taskSHA256:sha(line(task)),proofSHA256:sha(line(proof)),conclusion:f};console.log(key,keys.join(','),JSON.stringify(proof).length)}
writeFileSync(base+'/manifest.json',JSON.stringify(manifest,null,2)+'\n');



