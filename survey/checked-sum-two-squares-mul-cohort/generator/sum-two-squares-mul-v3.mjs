import '../tools/proofs.mjs'
import {vars,add,mul,eq,le,neg,and,conj,every,imp,exists,lemma,apply,use,via,sym,rw,have,gap,witnesses,cases,pack,request,entries} from '../tools/calculus.mjs'
import {notLe,weaken} from '../tools/order.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
const [a,b,x,y,u,v,r,t,A,B]=vars('a b x y u v r t A B')
const sq=x=>mul(x,x), sum=(x,y)=>add(sq(x),sq(y)), cross=(a,b)=>mul(2,mul(a,b))
lemma('s2s_gap',[A,B,r],[eq(add(A,r),B)],eq(add(sq(A),sq(B)),add(sq(r),cross(A,B))),
via(add(sq(A),sq(add(A,r))),rw(B,add(A,r),sym()),add(sq(r),cross(A,add(A,r))),'ring',rw(add(A,r),B,'hyp')))
const xu=mul(x,u),yv=mul(y,v),xv=mul(x,v),yu=mul(y,u),S=add(xv,yu)
const P=eq(a,sum(x,y)),Q=eq(b,sum(u,v)),G=eq(mul(a,b),sum(r,S)),goal=exists([r,t],eq(mul(a,b),sum(r,t)))
const expand=(A,B)=>via(mul(sum(x,y),sum(u,v)),rw(a,sum(x,y),'hyp',rw(b,sum(u,v),'hyp')),
add(add(sq(A),sq(B)),add(sq(xv),sq(yu))),'ring',
add(add(sq(r),cross(A,B)),add(sq(xv),sq(yu))),rw(add(sq(A),sq(B)),add(sq(r),cross(A,B)),apply('s2s_gap',[A,B,r])),
'ring')
lemma('s2s_mul_gap_left',[a,b,x,y,u,v,r],[P,Q,eq(add(xu,r),yv)],G,expand(xu,yv))
lemma('s2s_mul_gap_right',[a,b,x,y,u,v,r],[P,Q,eq(add(yv,r),xu)],G,expand(yv,xu))
lemma('s2s_mul',[a,b,x,y,u,v],[P,Q],goal,
cases(goal,le(xu,yv),
gap(r,xu,yv,witnesses([r,S],apply('s2s_mul_gap_left',[a,b,x,y,u,v,r]))),
gap(r,yv,xu,witnesses([r,S],apply('s2s_mul_gap_right',[a,b,x,y,u,v,r])),weaken(yv,xu,notLe(xu,yv)))))
const names=['s2s_mul_gap_left','s2s_mul_gap_right','s2s_mul']
lemma('scope_s2s_mul',[],[],conj(...names.map(n=>{const e=entries.get(n);return every(e.xs,e.hs.reduceRight((g,h)=>imp(h,g),e.goal))})),pack(...names.map(n=>use(n))))
const proof=request('scope_s2s_mul'),task=['pa',proof[1],'?'];console.log('bytes',JSON.stringify(proof).length)
const p=prover([]);try{const now=Date.now(),r=await p.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log(JSON.stringify(r.trial.issues??r.trial));process.exitCode=1}else{saveResult(r,process.argv[2]);console.log('checked',Date.now()-now,'ms',r.evidence.verification.producerCommand)}}finally{await p.close()}
