import '../tools/proofs.mjs'
import {vars,s,add,mul,eq,neg,imp,impl,and,every,intro,intros,mp,both,left,right,via,sym,rw,lemma,apply,use,have,invoke,induct,absurd,cases,request,gens} from '../tools/calculus.mjs'
import {change} from "../tools/order.mjs";
import {fib as F,even as E} from '../tools/graphs.mjs'
import {fibZero,fibOne,readFib,fibSum} from '../tools/fibonacci.mjs'
import {forward,reverse} from '../tools/divisibility.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
const [n,x,y,a,b,z,t,p,q]=vars('n x y a b z t p q')
const sq=x=>mul(x,x),pair=(x,y)=>add(mul(x,y),sq(x)),plus=(x,y)=>add(pair(x,y),1),even=(x,y)=>eq(sq(y),plus(x,y)),odd=(x,y)=>eq(add(sq(y),1),pair(x,y)),goal=(n,x,y)=>and(imp(E(n),even(x,y)),imp(neg(E(n)),odd(x,y)))
const prop=n=>every([x,y],impl(F(n,x),F(s(n),y),goal(n,x,y)))
const first=rw(x,0,fibZero(x),rw(y,1,fibOne(y)))
const base=gens([x,y],intros(2,both(intro(first),intro(absurd(mp(E(0),'hyp',['witness',0,'ring']))))))
const flip=use('nat_even_add_one',n),flip2=change(t=>and(imp(E(t),neg(E(n))),imp(neg(E(n)),E(t))),add(n,1),s(n),'ring',flip)
const old=invoke([p,q],[F(n,p),F(s(n),q)],goal(n,p,q),[a,x])
const nextEq=fibSum(n,a,x,y,'hyp','hyp','hyp')
const leftOld=mp(E(n),left(imp(neg(E(n)),odd(a,x)),'hyp'),intro(mp(neg(E(n)),reverse(E(s(n)),neg(E(n)),'hyp'), 'hyp')))
// Direct post parity use via exact prior identity. The parity flip is restated using a constructed iff.
const fwd=change(t=>imp(E(t),neg(E(n))),add(n,1),s(n),'ring',left(imp(neg(E(n)),E(add(n,1))),flip))
const rev=change(t=>imp(neg(E(n)),E(t)),add(n,1),s(n),'ring',right(imp(E(add(n,1)),neg(E(n))),flip))
const evenProof=via(add(pair(a,x),add(mul(a,x),sq(x))),'ring',add(add(sq(x),1),add(mul(a,x),sq(x))),rw(pair(a,x),add(sq(x),1),sym(mp(neg(E(n)),right(imp(E(n),even(a,x)),old),mp(E(s(n)),fwd,'hyp')))),'ring')
const oddProof=via(add(plus(a,x),add(mul(a,x),sq(x))),'ring',add(sq(x),add(mul(a,x),sq(x))),rw(plus(a,x),sq(x),sym(mp(E(n),left(imp(neg(E(n)),odd(a,x)),old),['dne',intro(mp(E(s(n)),'hyp',mp(neg(E(n)),rev,'hyp')))]))),'ring')
const step=gens([x,y],intros(2,readFib(n,a,have(eq(y,add(a,x)),nextEq,both(intro(rw(y,add(a,x),'hyp',evenProof)),intro(rw(y,add(a,x),'hyp',oddProof)))))))
lemma('scope_fib_cassini',[],[],every([n,x,y],impl(F(n,x),F(s(n),y),goal(n,x,y))),induct(n,base,step))
const proof=request('scope_fib_cassini'),task=['pa',proof[1],'?'];console.log('bytes',JSON.stringify(proof).length)
const worker=prover([]);try{const now=Date.now(),r=await worker.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log(JSON.stringify((r.trial.issues??[]).map(({reason,path,goal})=>({reason,path,goal}))));process.exitCode=1}else{saveResult(r,process.argv[2]);console.log('checked',Date.now()-now,'ms',r.evidence.verification.producerCommand)}}finally{await worker.close()}
