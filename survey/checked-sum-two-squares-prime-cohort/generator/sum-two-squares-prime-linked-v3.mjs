import '../tools/proofs.mjs'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,ap,pack,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr,request,entries,instantiate} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,prev,succLe,opposite,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelLt,cancelMulLt,posSucc,posPred,posMul} from '../tools/order.mjs'
import {prime as Pr} from '../tools/sequence.mjs'
import {power as P,quotient as Q,modEq as M} from '../tools/graphs.mjs'
import {mtrans,msym,changeM} from '../tools/modular.mjs'
import {iff,forward,reverse} from '../tools/divisibility.mjs'
import {bound} from '../tools/prime.mjs'
import {readPower} from '../tools/recursion.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {readFileSync} from 'node:fs'
const [p,k,l,w,t,x,y]=vars('prime pred half power root x y')
function liftRaw(f,ctx=[]){if(!Array.isArray(f))return f;const [op,...a]=f;if(op==='v')return ctx[a[0]];if(op==='all'||op==='ex'){const x=v('bound_'+ctx.length);return (op==='all'?all:ex)(x,liftRaw(a[0],[x,...ctx]))}return [op,...a.map(x=>liftRaw(x,ctx))]}
const priorRaw=JSON.parse(readFileSync('.work/quadratic-negone-checked/task.json'))[1][2]
const gridRaw=JSON.parse(readFileSync('.work/sum-two-squares-grid-checked/task.json'))[1]
const prior=liftRaw(priorRaw),grid=liftRaw(gridRaw);let core=prior,formal=[];for(let j=0;j<4;j++){formal.push(core.x);core=core.args[0]}
let core2=grid,formal2=[];for(let j=0;j<2;j++){formal2.push(core2.x);core2=core2.args[0]}
const sq=t=>mul(t,t),Sum=exists([x,y],eq(p,add(sq(x),sq(y)))),nega=neg(M(4,p,3)),f=eq(s(k),p)
const root=ex(t,M(p,sq(t),k)),law=ap(instantiate(formal,core,[p,k,l,w],'hyp'),[Pr(p),'hyp'],[f,'hyp'],[Q(p,2,l),'hyp'],[P(k,l,w),'hyp'])
const modNorm=M(p,add(sq(t),1),0)
const normProof=mtrans(p,add(sq(t),1),add(k,1),0,apply('nat_mod_eq_add_right',[p,sq(t),k,1]),
change(a=>M(p,a,0),p,add(k,1),via(s(k),sym(),'ring'),use('nat_modulus_mod_eq_zero',p)))
const pos=leLt(0,1,p,zero(1),bound(p))
const useGrid=ap(instantiate(formal2,core2,[p,t],'hyp'),[lt(0,p),pos],[modNorm,normProof])
const proofBody=obtain(k,eq(p,s(k)),posPred(p,pos),have(f,sym(),obtain(l,Q(p,2,l),use('quotient_total',p,2),readPower(k,l,w,
obtain(t,M(p,sq(t),k),reverse(root,nega,law,'hyp'),useGrid)))))
lemma('s2s_prime_linked',[],[prior,grid],all(p,impl(Pr(p),nega,Sum)),gen(p,intros(2,proofBody)))
const proof=request('s2s_prime_linked'),task=['pa',proof[1],'?'];console.log('bytes',JSON.stringify(proof).length)
const worker=prover([]);try{const now=Date.now(),r=await worker.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log(JSON.stringify(r.trial.issues??r.trial));process.exitCode=1}else{saveResult(r,process.argv[2]);console.log('checked',Date.now()-now,'ms',r.evidence.verification.producerCommand)}}finally{await worker.close()}
