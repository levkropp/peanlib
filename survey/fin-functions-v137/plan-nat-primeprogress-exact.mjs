// One immutable final PA proof with explicit native power/factorial graph totality.
import './primitive-final-stage.mjs';
import {entries,every,impl,conj,pack,lemma,use,request}from'../../tools/calculus.mjs';
import{json,sha,line}from'../../tools/environment.mjs';
import{saveCompactPlan}from'./plan-compact.mjs';
const names=['power_total','factorial_total','primitive_prime_progression_bounded'];
const formula=n=>{const e=entries.get(n);return every(e.xs,impl(...e.hs,e.goal))};
const name='primitive_prime_progression_host_bundle';lemma(name,[],[],conj(...names.map(formula)),pack(...names.map(n=>use(n))));
const pa=json('pa.json'),known=new Set(pa.map(e=>e[0])),req=request(name);if(req[2][0]==='library')req[2][1]=req[2][1].filter(e=>!known.has(e[0]));const task=['pa',req[1],'?'],id='natprimeprogress_'+sha(line(task)).slice(0,16),rows=[{name:'Nat.exists_prime_gt_modEq_one',task,ast:req[1],proof:req[2],id,binders:['k','n','hk'],host:'Peanlib.NatPrimeProgressExact.progression certificate n hk',normalizedType:'∀ {k:Nat} (n:Nat), k≠0 → ∃ p:Nat,Peanlib.NatPrimeProgressExact.PrimeCF p∧n<p∧p%k=1%k',normalizedOnly:true,natPrimeProgressSupport:true}];const compact=saveCompactPlan('.work/fin-functions/plans-nat-primeprogress-exact.json',rows);console.log(id,compact.expandedSHA256,rows.length,JSON.stringify(req).length);
