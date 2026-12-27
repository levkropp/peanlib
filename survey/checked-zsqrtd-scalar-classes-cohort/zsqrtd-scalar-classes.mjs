import '../tools/proofs.mjs'
import {entries,request,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,gen,gens,intro,intros,mp,pack,both,left,right,unpack,via,sym,rw,lemma,apply,use,have,spec,invoke,absurd,cases,witness} from '../tools/calculus.mjs'
import {ne,refl,zero,fromEq} from '../tools/order.mjs'
import {either} from '../tools/sequence.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
const [c,d,a,b,m,n]=vars('c d a b m n')
const sq=(c,a)=>mul(mul(c,a),a)
const NN=(c,d,[p,n],[q,m])=>conj(either(eq(n,0),eq(m,0)),imp(neg(eq(n,0)),le(sq(d,n),sq(c,q))),imp(neg(eq(m,0)),le(sq(c,m),sq(d,p))))
lemma('quad_nonnegg_positive',[c,d,a,b],[],NN(c,d,[a,0],[b,0]),pack(intro(absurd(mp(eq(0,0),'hyp','ring'))),intro(absurd(mp(eq(0,0),'hyp','ring'))),intro(absurd(mp(eq(0,0),'hyp','ring')))))
lemma('quad_extra_nontriv',[],[],neg(eq(0,1)),ne(0,1,witness(0)))
lemma('quad_extra_nat_cast_injective',[m,n],[eq(add(m,0),add(0,n))],eq(m,n),via(add(m,0),'ring',add(0,n),'hyp','ring'))
const target=['quad_extra_nontriv','quad_extra_nat_cast_injective','quad_nonnegg_positive']
const fm=k=>{const e=entries.get(k);return every(e.xs,e.hs.reduceRight((r,h)=>imp(h,r),e.goal))}
lemma('scope_quad_scalar_classes',[],[],conj(...target.map(fm)),pack(...target.map(k=>use(k))))
const proof=request('scope_quad_scalar_classes'),task=['pa',proof[1],'?']
const w=prover([]);try{console.log('bytes',JSON.stringify(proof).length);const r=await w.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log(JSON.stringify((r.trial.issues??[]).map(({goal,path,reason})=>({goal,path,reason}))));process.exitCode=1}else{saveResult(r,process.argv[2]);console.log('actual checked',r.evidence.sha256)}}finally{await w.close()}
