import '../../tools/proofs.mjs';import '../../tools/division.mjs';
import {vars,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,every,gen,gens,intro,intros,pack,both,lemma,apply,use,request} from '../../tools/calculus.mjs';
import {refl,change,notLe,convert} from '../../tools/order.mjs';import {quotient as Q} from '../../tools/graphs.mjs';import {iff,forward,reverse} from '../../tools/divisibility.mjs';
import {prover,saveResult,installReplayArtifacts} from '../../tools/prover.mjs';import {readFileSync} from 'node:fs';
const [k,a,b,q,n,ap,an,bp,bn]=vars('k a b q n ap an bp bn');
const law=apply('le_quotient_iff',[b,k,q,a]);
lemma('scope_nat_gc',[k,a,b,q],[lt(0,k),Q(b,k,q)],iff(le(mul(a,k),b),le(a,q)),
 both(
  intro(reverse(le(a,q),le(mul(k,a),b),law,change(t=>le(t,b),mul(a,k),mul(k,a),'ring','hyp'))),
  intro(change(t=>le(t,b),mul(k,a),mul(a,k),'ring',forward(le(a,q),le(mul(k,a),b),law)))
 ));
lemma('scope_nomax',[n],[],lt(n,s(n)),refl(s(n)));
const X=add(ap,bn),Y=add(bp,an),a1=le(add(add(ap,1),bn),add(add(an,0),bp)),b1=le(add(ap,add(bn,1)),add(an,add(bp,0)));
const h=apply('rp_not_le',[Y,X]);
lemma('scope_signed_gap',[ap,an,bp,bn],[neg(le(Y,X))],and(a1,b1),both(convert(add(add(ap,1),bn),add(add(an,0),bp),s(X),Y,h),convert(add(ap,add(bn,1)),add(an,add(bp,0)),s(X),Y,h)));
const fn=every([k,a,b,q],impl(lt(0,k),Q(b,k,q),iff(le(mul(a,k),b),le(a,q)))),sn=every([n],lt(n,s(n))),gap=every([ap,an,bp,bn],imp(neg(le(Y,X)),and(a1,b1)));
lemma('scope_order_residual',[],[],conj(fn,sn,gap),pack(use('scope_nat_gc'),use('scope_nomax'),use('scope_signed_gap')));
const id='scope_order_residual',proof=request(id),task=['pa',proof[1],'?'];console.log(id,JSON.stringify(proof).length);if(!process.env.TRIAL&&!process.env.VERIFY)throw Error('Explicit mode required');const worker=prover([]);try{if(process.env.TRIAL){const r=await worker.trials(task,[proof[2]]);console.log(JSON.stringify(r.results.map(x=>({ok:x.ok,error:x.error,issues:x.issues?.slice(0,4)}))));}else{let avail;do{avail=Number(readFileSync('/proc/meminfo','utf8').match(/MemAvailable:\s+(\d+)/)[1]);if(avail<7500000)await new Promise(r=>setTimeout(r,15000))}while(avail<7500000);const res=await worker.verify(task,proof,{receiptMode:'auto',retainArtifacts:true});if(!res.ok){console.log(res.trial?.issues?.slice(0,4));process.exitCode=1}else{const out='.work/order-residual/'+id;saveResult(res,out);console.log('retained',installReplayArtifacts(res,out));console.log('stock',res.evidence.sha256.task)}}}finally{await worker.close()}
