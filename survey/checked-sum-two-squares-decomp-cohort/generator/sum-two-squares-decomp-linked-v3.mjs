import '../tools/proofs.mjs'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,ap,pack,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr,request,entries,instantiate} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,prev,succLe,opposite,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelLt,cancelMulLt,posSucc,posPred,posMul} from '../tools/order.mjs'
import {modEq as M} from '../tools/graphs.mjs'
import {iff,forward,pos} from '../tools/divisibility.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {readFileSync} from 'node:fs'
const [n,a,b,x,y,t]=vars('n a b x y t')
const sq=x=>mul(x,x),sum=(x,y)=>add(sq(x),sq(y)),Root=n=>{const a=v('root');return ex(a,M(n,add(sq(a),1),0))}
const Sum=n=>{const [x,y]=vars('x y');return exists([x,y],eq(n,sum(x,y)))},Decomp=n=>{const [a,b]=vars('a b');return exists([a,b],and(eq(n,mul(sq(a),b)),Root(b)))}
function liftRaw(f,ctx=[]){if(!Array.isArray(f))return f;const [op,...a]=f;if(op==='v')return ctx[a[0]];if(op==='all'||op==='ex'){const x=v('bound_'+ctx.length);return (op==='all'?all:ex)(x,liftRaw(a[0],[x,...ctx]))}return [op,...a.map(x=>liftRaw(x,ctx))]}
const raw=JSON.parse(readFileSync('.work/sum-two-squares-coprime-checked/task.json'))[1],cop=liftRaw(raw),[,rootLaw,decompLaw]=cop,grid=liftRaw(JSON.parse(readFileSync('.work/sum-two-squares-grid-checked/task.json'))[1])
let c=decompLaw,vs=[];while(c?.op==='all'){vs.push(c.x);c=c.args[0]}
let g=grid,gs=[];while(g?.op==='all'){gs.push(g.x);g=g.args[0]}
const directForward=ap(instantiate(vs,c,[n,x,y],right(rootLaw)),[eq(n,sum(x,y)),'hyp'])
const R=M(b,add(sq(t),1),0)
const bPos=pos(b,intro(mp(eq(0,add(sq(t),1)),ne(0,add(sq(t),1),witness(sq(t),'ring')),sym(forward(M(0,add(sq(t),1),0),eq(add(sq(t),1),0),use('nat_mod_eq_zero_iff',add(sq(t),1),0),change(v=>M(v,add(sq(t),1),0),b,0,'hyp','hyp'))))))
const fromGrid=ap(instantiate(gs,g,[b,t],'hyp'),[lt(0,b),bPos],[R,'hyp'])
const back=obtainAll([a,b],and(eq(n,mul(sq(a),b)),Root(b)),'hyp',
unpack([eq(n,mul(sq(a),b)),Root(b)],'hyp',obtain(t,R,'hyp',
obtainAll([x,y],eq(b,sum(x,y)),fromGrid,witnesses([mul(a,x),mul(a,y)],
via(mul(sq(a),b),'hyp',mul(sq(a),sum(x,y)),rw(b,sum(x,y),'hyp'),'ring'))))))
lemma('scope_s2s_decomp_linked',[],[cop,grid],all(n,iff(Sum(n),Decomp(n))),gen(n,both(intro(obtainAll([x,y],eq(n,sum(x,y)),'hyp',directForward)),intro(back))))
const proof=request('scope_s2s_decomp_linked'),task=['pa',proof[1],'?'];console.log('bytes',JSON.stringify(proof).length)
const worker=prover([]);try{const now=Date.now(),r=await worker.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log(JSON.stringify(r.trial.issues??r.trial));process.exitCode=1}else{saveResult(r,process.argv[2]);console.log('checked',Date.now()-now,'ms',r.evidence.verification.producerCommand)}}finally{await worker.close()}
