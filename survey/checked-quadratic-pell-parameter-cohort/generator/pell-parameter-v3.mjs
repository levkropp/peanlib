import '../tools/proofs.mjs'
import {entries,vars,add,mul,s,eq,lt,le,neg,imp,conj,every,lemma,pack,both,use,apply,request,via,sym,intro,cases,absurd,witness} from '../tools/calculus.mjs'
import {zero,refl,plus,times,trans,convert,fromEq,weaken,cancel,conflict,notLe,posSucc} from '../tools/order.mjs'
import {sub} from '../tools/graphs.mjs'
import {subEq,subZero} from '../tools/truncated.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {resolve} from 'node:path'
const [a,d,A,B]=vars('a d A B');const a1=lt(1,a),sq=mul(a,a),sd=sub(sq,1,d),prm=eq(sq,add(d,1));
const sqGe=trans(2,4,sq,witness(2),convert(4,sq,mul(2,2),sq,times(2,a,2,a,'hyp','hyp')));
const oneLe=trans(1,2,sq,use('le_succ',1),sqGe);
const gapEq=subEq(sq,1,d,oneLe,'hyp');
lemma('pell_parameter_equation',[a,d],[a1,sd],prm,via(add(1,d),sym(gapEq),'ring'));
lemma('pell_parameter_positive',[a,d],[a1,sd],lt(0,d),cancel(1,d,1,convert(add(1,1),add(d,1),2,sq,sqGe,'ring',apply('pell_parameter_equation',[a,d]))));
const fwd=cases(eq(A,add(B,1)),le(B,A),via(add(B,1),sym(subEq(A,B,1,'hyp','hyp')),'rfl'),absurd(conflict(0,1,posSucc(0),fromEq(1,0,subZero(A,B,1,weaken(A,B,notLe(B,A,'hyp')),'hyp')))));
lemma('pell_sub_one_equation',[A,B],[sub(A,B,1)],eq(A,add(B,1)),fwd);
const ltBA=convert(s(B),A,add(B,1),A,fromEq(add(B,1),A,sym()));
lemma('pell_equation_sub_one',[A,B],[eq(A,add(B,1))],sub(A,B,1),both(intro(sym()),intro(absurd(conflict(B,A,ltBA,'hyp')))));
const names=['pell_parameter_equation','pell_parameter_positive','pell_sub_one_equation','pell_equation_sub_one'];lemma('scope_pell_parameter_gateway',[],[],conj(...names.map(k=>{const e=entries.get(k);return every(e.xs,e.hs.reduceRight((r,h)=>imp(h,r),e.goal))})),pack(...names.map(k=>use(k))));
const proof=request('scope_pell_parameter_gateway'),task=['pa',proof[1],'?'];console.log('claims',names.length,'bytes',JSON.stringify(proof).length);const worker=prover([]);try{const t=Date.now(),r=await worker.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log(JSON.stringify(r.trial.issues.map(i=>({reason:i.reason,path:i.path,claim:i.claim,goal:i.goal}))));process.exitCode=1}else{saveResult(r,resolve(process.argv[2]));console.log('checked',Date.now()-t,r.evidence.verification.producerCommand,r.evidence.peanis)}}finally{await worker.close()}
