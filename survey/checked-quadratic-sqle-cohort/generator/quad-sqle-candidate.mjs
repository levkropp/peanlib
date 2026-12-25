import '../tools/proofs.mjs'
import {entries,vars,s,add,mul,eq,lt,le,neg,imp,conj,every,lemma,pack,use,apply,request,have,intro,mp} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,notLe,notLt,conflict,weaken,plusLt,ltLe,convert} from '../tools/order.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {resolve} from 'node:path'
const [c,d,x,y,z,w,n,a,b]=vars('c d x y z w n a b');const sq=t=>mul(t,t),sc=(a,x)=>mul(mul(a,x),x),mix=(a,x,z)=>mul(a,mul(x,z));
const xy=le(sc(c,x),sc(d,y)),zw=le(sc(c,z),sc(d,w));
const cs=(c,a,b,p)=>times(mul(c,a),mul(c,b),a,b,times(c,c,a,b,refl(c),p),p);
lemma('quad_sqle_of_le',[c,d,x,y,z,w],[le(z,x),le(y,w),xy],zw,trans(sc(c,z),sc(c,x),sc(d,w),cs(c,z,x,'hyp'),trans(sc(c,x),sc(d,y),sc(d,w),'hyp',cs(d,y,w,'hyp'))));
lemma('quad_sq_cancel',[a,b],[le(sq(a),sq(b))],le(a,b),notLt(b,a,intro(conflict(sq(b),sq(a),ltLe(sq(b),sq(s(b)),sq(a),use('square_succ_strict',b),times(s(b),a,s(b),a,'hyp','hyp')),'hyp'))));
const mixed=apply('quad_sq_cancel',[mix(c,x,z),mix(d,y,w)],[convert(sq(mix(c,x,z)),sq(mix(d,y,w)),mul(sc(c,x),sc(c,z)),mul(sc(d,y),sc(d,w)),times(sc(c,x),sc(d,y),sc(c,z),sc(d,w),'hyp','hyp'))]);
lemma('quad_sqle_mixed',[c,d,x,y,z,w],[xy,zw],le(mix(c,x,z),mix(d,y,w)),mixed);
const L=(c,x,z)=>add(add(sc(c,x),sc(c,z)),mul(2,mix(c,x,z)));
const aligned=plus(add(sc(c,x),sc(c,z)),add(sc(d,y),sc(d,w)),mul(2,mix(c,x,z)),mul(2,mix(d,y,w)),plus(sc(c,x),sc(d,y),sc(c,z),sc(d,w),'hyp','hyp'),times(2,2,mix(c,x,z),mix(d,y,w),refl(2),apply('quad_sqle_mixed',[c,d,x,y,z,w])));
lemma('quad_sqle_add',[c,d,x,y,z,w],[xy,zw],le(sc(c,add(x,z)),sc(d,add(y,w))),convert(sc(c,add(x,z)),sc(d,add(y,w)),L(c,x,z),L(d,y,w),aligned));
lemma('quad_sqle_smul',[c,d,x,y,n],[xy],le(sc(c,mul(n,x)),sc(d,mul(n,y))),convert(sc(c,mul(n,x)),sc(d,mul(n,y)),mul(sq(n),sc(c,x)),mul(sq(n),sc(d,y)),times(sq(n),sq(n),sc(c,x),sc(d,y),refl(sq(n)),'hyp')));
const revXY=le(sc(d,y),sc(c,x)),hsum=le(sc(c,add(x,z)),sc(d,add(y,w)));
const weaker=weaken(sc(d,w),sc(c,z));
const mixrev=apply('quad_sqle_mixed',[d,c,y,x,w,z],['hyp',weaker]);
const strictSum=plusLt(sc(d,w),sc(c,z),sc(d,y),sc(c,x),'hyp','hyp');
const fullStrict=plusLt(add(sc(d,w),sc(d,y)),add(sc(c,z),sc(c,x)),mul(2,mix(d,y,w)),mul(2,mix(c,x,z)),strictSum,times(2,2,mix(d,y,w),mix(c,x,z),refl(2),mixrev));
const strictConverted=convert(s(sc(d,add(y,w))),sc(c,add(x,z)),s(add(add(sc(d,w),sc(d,y)),mul(2,mix(d,y,w)))),add(add(sc(c,z),sc(c,x)),mul(2,mix(c,x,z))),fullStrict);
lemma('quad_sqle_cancel',[c,d,x,y,z,w],[revXY,hsum],zw,notLt(sc(d,w),sc(c,z),intro(conflict(sc(d,add(y,w)),sc(c,add(x,z)),strictConverted,'hyp'))));
const names=['quad_sqle_of_le','quad_sqle_mixed','quad_sqle_add','quad_sqle_smul','quad_sqle_cancel'];
lemma('scope_quad_sqle_bundle',[],[],conj(...names.map(k=>{const e=entries.get(k);return every(e.xs,e.hs.reduceRight((r,h)=>imp(h,r),e.goal))})),pack(...names.map(k=>use(k))));
const proof=request('scope_quad_sqle_bundle'),task=['pa',proof[1],'?']; console.log('claims',names.length,'bytes',JSON.stringify(proof).length);const worker=prover([]);
try{const t=Date.now(),r=await worker.verify(task,proof,{receiptMode:'checked'});if(!r.ok){console.log(JSON.stringify(r.trial.issues.map(i=>({reason:i.reason,path:i.path,claim:i.claim,goal:i.goal})))) ;process.exitCode=1}else{saveResult(r,resolve(process.argv[2]));console.log('checked',Date.now()-t)}}finally{await worker.close()}
