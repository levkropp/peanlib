// Prime progression arithmetic prerequisites: period ⇒ coprime, FLT/order and factorial exclusion.
// This is not a Mathlib exact source credit until the full existence theorem is proved.
import '../../tools/proofs.mjs';
import {pathToFileURL}from'node:url';
import '../../.work/prime-cyclic-flt-helpers.mjs';
import {Per,least,openPer}from'../../.work/prime-cyclic-period-helpers.mjs';
import {vars,s,add,mul,eq,lt,le,neg,and,all,ex,impl,gen,intro,intros,obtain,unpack,witness,via,sym,both,have,invoke,lemma,request,apply,use,mp} from '../../tools/calculus.mjs';
import {power as P,modEq as M,coprime as C,sub as Sub,factorial as F} from '../../tools/graphs.mjs';
import {divides as D,prime as Pr} from '../../tools/sequence.mjs';
import {peelPower} from '../../tools/power.mjs';
import {change,posPred,notLe,weaken} from '../../tools/order.mjs';
import {changeM,mtrans,msym} from '../../tools/modular.mjs';
import {dividesMul}from'../../tools/scaling.mjs';
import {primeC,bound}from'../../tools/prime.mjs';
import {flipC}from'../../tools/coprime.mjs';
import {iff}from'../../tools/divisibility.mjs';
import {dividesThrough}from'../../tools/euclid.mjs';
import {readPower,samePower}from'../../tools/recursion.mjs';
import {subEq}from'../../tools/truncated.mjs';
import {json,here,sha,line}from'../../tools/environment.mjs';
import {prover,saveResult,installReplayArtifacts}from'../../tools/prover.mjs';
const[p,a,n,k,u,v,d,m,j,z,t,f]=vars('ordP ordA ordN ordK ordU ordV ordD ordM ordJ ordZ ordT ordF');
const powU=add(u,1),plusOne=p=>changeM(p,powU,1,powU,add(0,1),apply('nat_mod_eq_add_right',[p,u,0,1],[apply('dvd_mod_eq_zero_nat',[p,u])]),'ring','ring');
const fromPer=openPer(p,a,k,z,apply('mod_eq_zero_dvd',[p,u],[apply('nat_mod_eq_add_right_cancel_prime',[p,u,0,1],[changeM(p,powU,add(0,1),z,1,'hyp',samePower(a,k,z,powU),'ring')])]));
lemma('primitive_period_dvd_difference',[p,a,k,u],[P(a,k,powU)],iff(D(p,u),Per(p,a,k)),both(intro(witness(powU,both('hyp',plusOne(p)))),intro(fromPer)));
const periodExcludesBase=intro(openPer(p,a,k,z,obtain(t,eq(k,s(t)),posPred(k),peelPower(a,t,z,v,mp(D(p,1),apply('nat_prime_not_dvd_one',[p]),apply('mod_eq_zero_dvd',[p,1],[mtrans(p,1,z,0,msym(p,z,1),apply('dvd_mod_eq_zero_nat',[p,z],[change(j=>D(p,j),mul(v,a),z,sym(),dividesMul(p,v,a,'hyp'))]))])),change(j=>P(a,j,z),k,s(t),'hyp','hyp')))));
lemma('primitive_positive_period_excludes_base',[p,a,k],[Pr(p),lt(0,k),Per(p,a,k)],neg(D(p,a)),periodExcludesBase);
const cop=flipC(p,a,primeC(p,a,'hyp',apply('primitive_positive_period_excludes_base',[p,a,k])));
const pMinus=obtain(t,Sub(p,1,t),use('sub_total',p,1),readPower(a,t,z,have(Per(p,a,t),witness(z,both('hyp',apply('scope_flt_coprime_view',[p,a,t,z],['hyp',cop,'hyp','hyp']))),have(D(k,t),apply('lucas_min_period_divides',[p,a,k,t]),changeM(k,p,1,add(t,1),add(0,1),apply('nat_mod_eq_add_right',[k,t,0,1],[apply('dvd_mod_eq_zero_nat',[k,t])]),via(add(1,t),'ring',subEq(p,1,t,weaken(1,p,bound(p)))),'ring')))));
lemma('primitive_full_period_congruent_one',[p,a,k],[Pr(p),lt(0,k),Per(p,a,k),least(p,a,k)],M(k,p,1),pMinus);
const nonbase=apply('primitive_positive_period_excludes_base',[p,a,k]);
const large=notLe(p,n,intro(mp(D(p,a),nonbase,dividesThrough(p,f,a,invoke([j],[F(n,j)],D(p,j),[f],['hyp'],apply('nat_dvd_factorial',[p,n],[weaken(1,p,bound(p)),'hyp'])),'hyp'))));
lemma('primitive_period_factorial_excludes_small',[p,a,k,n,f],[Pr(p),lt(0,k),Per(p,a,k),F(n,f),D(f,a)],lt(n,p),large);
lemma('primitive_full_order_progression',[p,a,k,n,f],[Pr(p),lt(0,k),Per(p,a,k),least(p,a,k),F(n,f),D(f,a)],and(lt(n,p),M(k,p,1)),both(apply('primitive_period_factorial_excludes_small',[p,a,k,n,f]),apply('primitive_full_period_congruent_one',[p,a,k])));
const names=['primitive_period_dvd_difference','primitive_positive_period_excludes_base','primitive_period_factorial_excludes_small','primitive_full_order_progression'];
if(process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href){
const pa=json('pa.json'),known=new Set(pa.map(e=>e[0])),worker=prover(pa);try{for(const name of names.slice(Number(process.env.PRIMITIVE_STAGE_FROM??0))){const req=request(name);if(req[2][0]==='library')req[2][1]=req[2][1].filter(e=>!known.has(e[0]));const task=['pa',req[1],'?'],id=name+'_'+sha(line(task)).slice(0,16),result=await worker.verify(task,req,{retainArtifacts:true});if(!result.ok){console.log(JSON.stringify(result).slice(0,3000));throw Error('PA checker rejected '+name)}const dir=here('.work/primitive-progression-stage',id);saveResult(result,dir);installReplayArtifacts(result,dir);console.log('VERIFIED PA PREREQUISITE',name,id)}}finally{await worker.close()}

}

