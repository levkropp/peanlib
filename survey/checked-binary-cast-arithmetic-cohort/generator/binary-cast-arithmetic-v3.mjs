import '../tools/proofs.mjs'
import './binary-div-concrete-v3-defs.mjs'
import './binary-compare-concrete-v3-defs.mjs'
import {entries,request,vars,s,add,mul,eq,lt,le,neg,imp,and,conj,every,intro,pack,both,left,right,via,sym,rw,lemma,apply,use,witness,witnesses,mp,absurd,cases} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,succLe,conflict,ltLe,leLt,eqLE,convert,change,notLt,ne,weaken,plusLt,timesLt,posMul,cancelMulLt} from '../tools/order.mjs'
import {division as Div,modEq as M,gcd as G,power as Pow} from '../tools/graphs.mjs'
import {pos} from '../tools/divisibility.mjs'
import {gTransfer,flipG} from '../tools/euclid.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {resolve} from 'node:path'
const [a,b,p,q,e,r,g]=vars('a b p q bit r gcd')
const tw=a=>add(a,a)
lemma('binary_size_div2',[a,e],[lt(e,2)],Div(add(tw(a),e),2,a,e),both('hyp','ring'));
lemma('binary_size_upper_append',[a,p,e],[lt(a,p),le(e,1)],lt(add(tw(a),e),tw(p)),change(t=>lt(add(tw(a),e),t),add(tw(p),0),tw(p),'ring',apply('binary_cmp_strict_bits',[a,p,e,0],['hyp','hyp',zero(1)])));
const pPos=leLt(0,a,p,zero(a),'hyp'),qPos=leLt(0,b,q,zero(b),'hyp');
const prodZero=change(t=>lt(t,mul(p,q)),0,mul(a,b),rw(b,0,'hyp'),posMul(p,q,pPos,qPos));
const prodLt=timesLt(a,p,b,q,'hyp',pos(b,'hyp'),weaken(b,q,'hyp'));
lemma('binary_size_product_bound',[a,b,p,q],[lt(a,p),lt(b,q)],lt(mul(a,b),mul(p,q)),cases(lt(mul(a,b),mul(p,q)),eq(b,0),prodZero,prodLt));
const basePos=pos(a,'hyp'),baseB=ltLe(0,a,b,basePos,'hyp'),baseBad=conflict(mul(a,b),1,'hyp',posMul(a,b,basePos,baseB));
lemma('binary_gcd_fuel_zero',[a,b],[le(a,b),lt(mul(a,b),1)],eq(a,0),cases(eq(a,0),eq(a,0),'hyp',absurd(baseBad)));
const divEq=eq(add(mul(a,q),r),b),ltRA=lt(r,a);
const rEqB=via(add(mul(a,q),r),sym(),rw(q,0,'hyp'));
const qNZ=intro(conflict(r,a,'hyp',change(t=>le(a,t),b,r,rEqB,'hyp')));
const qPosNZ=pos(q,qNZ),aLeAQ=convert(a,mul(a,q),mul(a,1),mul(a,q),times(a,a,1,q,refl(a),qPosNZ));
const twoRlt=change(t=>lt(mul(2,r),t),add(mul(a,q),r),b,'hyp',change(t=>lt(t,add(mul(a,q),r)),tw(r),mul(2,r),'ring',plusLt(r,mul(a,q),r,r,ltLe(r,a,mul(a,q),'hyp',aLeAQ),refl(r))));
const prodLt2=timesLt(mul(2,r),b,a,a,twoRlt,'hyp',refl(a));
// Need strict product bound rather than le+le; preserve strictness of first comparison.
const strictProdChain=trans(s(mul(mul(2,r),a)),mul(b,a),mul(2,p),prodLt2,change(t=>le(t,mul(2,p)),mul(a,b),mul(b,a),'ring',weaken(mul(a,b),mul(2,p),'hyp')));
const stepFinal=cancelMulLt(mul(r,a),p,2,change(t=>lt(mul(mul(r,a),2),t),mul(2,p),mul(p,2),'ring',change(t=>lt(t,mul(2,p)),mul(mul(2,r),a),mul(mul(r,a),2),'ring',strictProdChain)));
lemma('binary_gcd_fuel_step',[a,b,p,q,r],[lt(0,a),le(a,b),lt(r,a),divEq,lt(mul(a,b),mul(2,p))],lt(mul(r,a),p),stepFinal);
const modBR=witnesses([0,q],via(b,'ring',add(mul(a,q),r),sym(),'ring'));
lemma('binary_gcd_graph_step',[a,b,q,r,g],[lt(r,a),divEq,G(a,b,g)],G(r,a,g),gTransfer(a,b,r,g,modBR,flipG(a,b,g,'hyp')));
const baseNames=['binary_sub_shift_balance','binary_sub_positive','binary_sub_negative','binary_div_aux_small','binary_div_aux_large','binary_div_append','division_total','division_unique','binary_pred_cancel','nat_mod_eq_zero_iff_dvd','binary_quot_zero','binary_rem_zero','binary_pred_inverse'];
const cmpNames=['binary_cmp_strict_bits','binary_cmp_equal_bits','binary_cmp_positive_bit','binary_cmp_no_back','binary_cmp_no_eq','binary_cmp_le_of_not_lt'];
const sizeNames=['binary_size_div2','binary_size_upper_append','binary_size_product_bound','binary_gcd_fuel_zero','binary_gcd_fuel_step','binary_gcd_graph_step','gcd_zero_left','gcd_symm','power_total','power_mono_exponent','power_add_exponents'];
const arithmetic=[]
const claim=(name,xs,l,r)=>{lemma(name,xs,[],eq(l,r),'ring'); arithmetic.push(name)};
claim('binary_succ_odd',[a],tw(s(a)),s(s(tw(a))));
claim('binary_add_even_even',[a,b],tw(add(a,b)),add(tw(a),tw(b)));
claim('binary_add_even_odd',[a,b],s(tw(add(a,b))),add(tw(a),s(tw(b))));
claim('binary_add_odd_even',[a,b],s(tw(add(a,b))),add(s(tw(a)),tw(b)));
claim('binary_add_odd_odd',[a,b],tw(s(add(a,b))),add(s(tw(a)),s(tw(b))));
claim('binary_mul_even',[a,b],tw(mul(a,b)),mul(a,tw(b)));
claim('binary_mul_odd',[a,b],add(tw(mul(a,b)),a),mul(a,s(tw(b))));
claim('binary_two_double',[a],mul(2,a),tw(a));
const names=[...baseNames,...cmpNames,...sizeNames,...arithmetic];
lemma('scope_binary_cast_arithmetic_gateway',[],[],conj(...names.map(k=>{const e=entries.get(k);return every(e.xs,e.hs.reduceRight((r,h)=>imp(h,r),e.goal))})),pack(...names.map(k=>use(k))));
const proof=request('scope_binary_cast_arithmetic_gateway'),task=['pa',proof[1],'?'];console.log('claims',names.length,'bytes',JSON.stringify(proof).length);const worker=prover([]);try{const t=Date.now(),r=await worker.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log(JSON.stringify(r.trial.issues.map(i=>({reason:i.reason,path:i.path,claim:i.claim,goal:i.goal}))));process.exitCode=1}else{saveResult(r,resolve(process.argv[2]));console.log('checked',Date.now()-t,'ms',r.evidence.verification.producerCommand,r.evidence.peanis)}}finally{await worker.close()}
