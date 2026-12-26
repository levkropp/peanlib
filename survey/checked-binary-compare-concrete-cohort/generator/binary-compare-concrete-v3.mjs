import '../tools/proofs.mjs'
import {entries,request,vars,s,add,mul,eq,lt,le,neg,imp,and,conj,every,intro,pack,both,via,sym,rw,lemma,apply,use,witness,mp} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,succLe,conflict,ltLe,leLt,eqLE,convert,change,notLt,ne,weaken,plusLt} from '../tools/order.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {resolve} from 'node:path'
const [a,b,e,f,p,n,P,N]=vars('a b aBit bBit positive negative positive2 negative2')
const tw=x=>add(x,x),aa=add(tw(a),e),bb=add(tw(b),f);
const lo1=convert(s(aa),tw(s(a)),add(tw(a),s(e)),add(tw(a),2),plus(tw(a),tw(a),s(e),2,refl(tw(a)),succLe(e,1,'hyp')));
const lo2=plus(s(a),b,s(a),b,'hyp','hyp');
const lo3=witness(f);
lemma('binary_cmp_strict_bits',[a,b,e,f],[lt(a,b),le(e,1),le(f,1)],lt(aa,bb),trans(s(aa),tw(s(a)),bb,lo1,trans(tw(s(a)),tw(b),bb,lo2,lo3)));
const eqBits=change(x=>lt(aa,add(tw(x),f)),a,b,'hyp',change(x=>lt(x,add(tw(a),f)),add(e,tw(a)),aa,'ring',change(x=>lt(add(e,tw(a)),x),add(f,tw(a)),add(tw(a),f),'ring',plusLt(e,f,tw(a),tw(a),'hyp',refl(tw(a))))));
lemma('binary_cmp_equal_bits',[a,b,e,f],[eq(a,b),lt(e,f)],lt(aa,bb),eqBits);
lemma('binary_cmp_positive_bit',[a,e],[lt(0,a)],lt(1,aa),trans(2,tw(a),aa,convert(2,tw(a),add(1,1),tw(a),plus(1,a,1,a,'hyp','hyp')),witness(e)));
lemma('binary_cmp_no_back',[a,b],[lt(a,b)],neg(lt(b,a)),intro(conflict(a,b,'hyp',weaken(b,a,'hyp'))));
lemma('binary_cmp_no_eq',[a,b],[lt(a,b)],neg(eq(a,b)),ne(a,b,'hyp'));
lemma('binary_cmp_le_of_not_lt',[a,b],[],and(imp(le(a,b),neg(lt(b,a))),imp(neg(lt(b,a)),le(a,b))),both(intros2(),intro(notLt(b,a,'hyp'))));
function intros2(){return intro(intro(conflict(b,a,'hyp','hyp')))}
const names=['binary_cmp_strict_bits','binary_cmp_equal_bits','binary_cmp_positive_bit','binary_cmp_no_back','binary_cmp_no_eq','binary_cmp_le_of_not_lt'];
lemma('scope_binary_cmp_concrete_gateway',[],[],conj(...names.map(k=>{const e=entries.get(k);return every(e.xs,e.hs.reduceRight((r,h)=>imp(h,r),e.goal))})),pack(...names.map(k=>use(k))));
const proof=request('scope_binary_cmp_concrete_gateway'),task=['pa',proof[1],'?'];console.log('claims',names.length,'bytes',JSON.stringify(proof).length);const worker=prover([]);try{const t=Date.now(),r=await worker.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log(JSON.stringify(r.trial.issues.map(i=>({reason:i.reason,path:i.path,claim:i.claim,goal:i.goal}))));process.exitCode=1}else{saveResult(r,resolve(process.argv[2]));console.log('checked',Date.now()-t,'ms',r.evidence.verification.producerCommand,r.evidence.peanis)}}finally{await worker.close()}
