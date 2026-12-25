import '../tools/proofs.mjs'
import {entries,vars,add,mul,eq,le,lt,imp,conj,every,lemma,pack,use,apply,request,have,rw} from '../tools/calculus.mjs'
import {zero,refl,plus,times,trans,convert,fromEq,change} from '../tools/order.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {resolve} from 'node:path'
const [k,a,b]=vars('k a b');const sq=x=>mul(x,x),sum=add(sq(a),mul(k,sq(b))),neu=([a,b])=>[b,a],pairAdd=([a,b],[c,d])=>[add(a,c),add(b,d)],pairMul=([a,b],[c,d])=>[add(mul(a,c),mul(b,d)),add(mul(b,c),mul(a,d))];const norm=(d,x,y)=>pairAdd(pairMul(x,x),neu(pairMul(pairMul(d,y),y)));const names=[];
for(let i=0;i<4;i++){const x=i&2?[0,a]:[a,0],y=i&1?[0,b]:[b,0],[p,n]=norm([0,k],x,y),name='quad_norm_nonpos_'+i;lemma(name,[k,a,b],[],eq(add(p,0),add(n,sum)),'ring');names.push(name)}
lemma('quad_norm_nonpos_order',[k,a,b],[],le(0,sum),zero(sum));names.push('quad_norm_nonpos_order');
const left=trans(a,sq(a),sum,use('self_le_square',a),convert(sq(a),sum,add(sq(a),0),sum,plus(sq(a),sq(a),0,mul(k,sq(b)),refl(sq(a)),zero(mul(k,sq(b))))));
const right=trans(b,sq(b),sum,use('self_le_square',b),trans(sq(b),mul(k,sq(b)),sum,convert(sq(b),mul(k,sq(b)),mul(1,sq(b)),mul(k,sq(b)),times(1,k,sq(b),sq(b),'hyp',refl(sq(b)))),convert(mul(k,sq(b)),sum,add(0,mul(k,sq(b))),sum,plus(0,sq(a),mul(k,sq(b)),mul(k,sq(b)),zero(sq(a)),refl(mul(k,sq(b)))))));
lemma('quad_norm_nonpos_zero_a',[k,a,b],[lt(0,k),eq(sum,0)],eq(a,0),apply('rp_zero_equal',[a],[change(t=>le(a,t),sum,0,'hyp',left)]));names.push('quad_norm_nonpos_zero_a');
lemma('quad_norm_nonpos_zero_b',[k,a,b],[lt(0,k),eq(sum,0)],eq(b,0),apply('rp_zero_equal',[b],[change(t=>le(b,t),sum,0,'hyp',right)]));names.push('quad_norm_nonpos_zero_b');
lemma('quad_norm_nonpos_zero_reverse',[k,a,b],[eq(a,0),eq(b,0)],eq(sum,0),rw(a,0,'hyp',rw(b,0,'hyp')));names.push('quad_norm_nonpos_zero_reverse');
lemma('scope_quad_norm_nonpos_bundle',[],[],conj(...names.map(n=>{const e=entries.get(n);return every(e.xs,e.hs.reduceRight((r,h)=>imp(h,r),e.goal))})),pack(...names.map(k=>use(k))));
const proof=request('scope_quad_norm_nonpos_bundle'),task=['pa',proof[1],'?'];console.log('claims',names.length,'bytes',JSON.stringify(proof).length);const worker=prover([]);try{const t=Date.now(),r=await worker.verify(task,proof,{receiptMode:'checked'});if(!r.ok){console.log(JSON.stringify(r.trial.issues.map(i=>({reason:i.reason,path:i.path,claim:i.claim,goal:i.goal}))));process.exitCode=1}else{saveResult(r,resolve(process.argv[2]));console.log('checked',Date.now()-t)}}finally{await worker.close()}
