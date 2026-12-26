import '../tools/proofs.mjs'
import {entries,request,vars,add,mul,s,eq,le,lt,neg,imp,conj,every,all,exists,ex,gens,intro,pack,unpack,obtain,obtainAll,gap,witness,via,sym,rw,lemma,apply,use,have,spec,invoke,absurd,cases} from '../tools/calculus.mjs'
import {refl,zero,trans,plusLt,ltLe,leLt,weaken,change,posPred} from '../tools/order.mjs'
import {power as Pow} from '../tools/graphs.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {resolve} from 'node:path'
const [a,b,n,z,c,q]=vars('a b exponent value c q')
const dn=add(mul(b,b),1),dp=mul(mul(2,a),b)
const bound=apply('power_mono_exponent',[b,1,n,b,z],['hyp','hyp',use('power_at_one',b),'hyp']);
const ltBA=leLt(b,z,a,bound,'hyp');
const pad=add(add(mul(c,c),mul(3,c)),mul(q,add(mul(2,c),1)));
const good=witness(pad,rw(a,add(s(b),q),sym(),rw(b,s(c),'hyp')));
const dBound=obtain(c,eq(b,s(c)),posPred(b,'hyp'),gap(q,s(b),a,good,ltBA));
const result=ltLe(add(z,dn),add(a,dn),dp,plusLt(z,a,dn,dn,'hyp',refl(dn)),dBound);
lemma('pell_power_strict_modulus_bound',[a,b,n,z],[lt(0,b),lt(0,n),lt(z,a),Pow(b,n,z)],lt(add(z,dn),dp),result);
const names=['power_total','pell_power_strict_modulus_bound'];lemma('scope_pell_power_strict_bound_gateway',[],[],conj(...names.map(k=>{const e=entries.get(k);return every(e.xs,e.hs.reduceRight((r,h)=>imp(h,r),e.goal))})),pack(...names.map(k=>use(k))));
const proof=request('scope_pell_power_strict_bound_gateway'),task=['pa',proof[1],'?'];console.log('claims',names.length,'bytes',JSON.stringify(proof).length);const worker=prover([]);try{const t=Date.now(),r=await worker.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log(JSON.stringify(r.trial.issues.map(i=>({reason:i.reason,path:i.path,claim:i.claim,goal:i.goal}))));process.exitCode=1}else{saveResult(r,resolve(process.argv[2]));console.log('checked',Date.now()-t,'ms',r.evidence.verification.producerCommand,r.evidence.peanis)}}finally{await worker.close()}
