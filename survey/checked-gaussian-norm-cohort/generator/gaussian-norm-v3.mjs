import '../tools/proofs.mjs'
import {request,vars,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,gen,gens,intro,intros,mp,pack,both,unpack,via,sym,rw,lemma,apply,use,have,spec,invoke,absurd,cases,witness} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,conflict,strict,ne,ltLe,weaken,posMul} from '../tools/order.mjs'
import {pos} from '../tools/divisibility.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {resolve} from 'node:path'
const [a,b,p,q]=vars('realMagnitude imaginaryMagnitude outputPositive outputNegative')
const sq=x=>mul(x,x),S=add(sq(a),sq(b)),nz=x=>neg(eq(x,0));
const normG=(a,b,p,q)=>and(eq(add(add(sq(a),sq(b)),q),p),eq(mul(p,q),0))
const qpos=pos(q)
const qlep=witness(S,via(add(S,q),'ring','hyp'))
const ppos=ltLe(0,q,p,qpos,qlep)
const qzero=['dne',intro(mp(eq(0,mul(p,q)),ne(0,mul(p,q),posMul(p,q,ppos,qpos)),sym()))]
lemma('gaussian_norm_neg_zero',[a,b,p,q],[normG(a,b,p,q)],eq(q,0),unpack([eq(add(S,q),p),eq(mul(p,q),0)],'hyp',qzero))
lemma('gaussian_norm_pos_mag',[a,b,p,q],[normG(a,b,p,q)],eq(p,S),unpack([eq(add(S,q),p),eq(mul(p,q),0)],'hyp',via(add(S,q),sym(),rw(q,0,apply('gaussian_norm_neg_zero',[a,b,p,q]),'ring'))))
const eqSq=x=>eq(sq(x),0)
const aSmall=witness(sq(b),'ring'),bSmall=witness(sq(a),'ring')
const sqZero=(x,y,hle)=>['dne',intro(conflict(0,sq(x),posMul(x,x,pos(x),pos(x)),trans(sq(x),S,0,hle,fromEq(S,0,'hyp'))))]
const zeroToBoth=have(eq(S,0),via(p,sym(apply('gaussian_norm_pos_mag',[a,b,p,q])),'hyp'),both(sqZero(a,b,aSmall),sqZero(b,a,bSmall)))
const bothToZero=unpack([eq(a,0),eq(b,0)],'hyp',via(S,apply('gaussian_norm_pos_mag',[a,b,p,q]),rw(a,0,'hyp',rw(b,0,'hyp','ring'))))
lemma('gaussian_norm_zero_iff',[a,b,p,q],[normG(a,b,p,q)],['iff',eq(p,0),and(eq(a,0),eq(b,0))],both(intro(zeroToBoth),intro(bothToZero)))
const Z=and(eq(a,0),eq(b,0))
const nzero=intro(mp(eq(p,0),'hyp',zeroToBoth))
const ppos2=pos(p,intro(mp(Z,'hyp',zeroToBoth)))
const positive=both(intros(2,mp(eq(0,p),ne(0,p),sym(bothToZero))),intro(ppos2))
lemma('gaussian_norm_positive_iff',[a,b,p,q],[normG(a,b,p,q)],['iff',lt(0,p),neg(Z)],positive)
const target=every([a,b,p,q],impl(normG(a,b,p,q),conj(eq(q,0),eq(p,S),['iff',eq(p,0),Z],['iff',lt(0,p),neg(Z)])))
lemma('scope_gaussian_norm',[],[],target,gens([a,b,p,q],intro(pack(apply('gaussian_norm_neg_zero',[a,b,p,q]),apply('gaussian_norm_pos_mag',[a,b,p,q]),apply('gaussian_norm_zero_iff',[a,b,p,q]),apply('gaussian_norm_positive_iff',[a,b,p,q])))))
const proof=request('scope_gaussian_norm'),task=['pa',proof[1],'?']
const worker=prover([]);try{console.log('bytes',JSON.stringify(proof).length);const now=Date.now(),r=process.argv.includes('--trial')?await worker.attempt(task,proof[2]):await worker.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log(JSON.stringify((r.trial.issues??[]).map(({goal,path,reason})=>({goal,path,reason}))));process.exitCode=1}else{if(r.kernel)saveResult(r,resolve(process.argv[2]));console.log('accepted',Date.now()-now,r.kernel)}}finally{await worker.close()}
