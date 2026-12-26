import '../../tools/proofs.mjs';
import '../../tools/append.mjs';
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,ex,exists,gen,gens,intro,intros,pack,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,lemma,apply,use,have,spec,invoke,absurd,request,entries,cases,mp} from '../../tools/calculus.mjs';
import {zero,change,ne,strict} from '../../tools/order.mjs';
import {divides as D,entry as E,either} from '../../tools/sequence.mjs';
import {sameEntry} from '../../tools/entry.mjs';
import {pos} from '../../tools/divisibility.mjs';
import {prover,saveResult} from '../../tools/prover.mjs';
const [n,t,A,B,i,x,y]=vars('n t A B i x y');
const Proper=(n,i)=>and(lt(0,i),D(i,n));
const SelStep=(n,i,x,y)=>either(eq(y,x),conj(lt(0,i),D(i,n),eq(y,add(x,i))));
const AllStep=(n,i,x,y)=>and(imp(Proper(n,i),eq(y,add(x,i))),imp(neg(Proper(n,i)),eq(y,x)));
const rule=(n,A,B,Step)=>{const [i,x,y]=vars('i x y');return every([i,x,y],impl(lt(i,n),E(A,B,i,x),E(A,B,s(i),y),Step(n,i,x,y)))};
const Trace=(n,t,Step)=>{const [A,B]=vars('code stride');return exists([A,B],conj(E(A,B,0,0),rule(n,A,B,Step),E(A,B,n,t)))};
const Pseudo=n=>and(lt(0,n),Trace(n,n,SelStep));
const Abundant=n=>{const t=v('abundancy sum');return ex(t,and(Trace(n,t,AllStep),lt(n,t)))};
const Weird=n=>and(Abundant(n),neg(Pseudo(n)));
const impossible=intro(obtain(t,and(Trace(0,t,AllStep),lt(0,t)),left(neg(Pseudo(0)),'hyp'),
 unpack([Trace(0,t,AllStep),lt(0,t)],'hyp',obtainAll([A,B],conj(E(A,B,0,0),rule(0,A,B,AllStep),E(A,B,0,t)),'hyp',
 unpack([E(A,B,0,0),rule(0,A,B,AllStep),E(A,B,0,t)],'hyp',mp(eq(0,t),ne(0,t,'hyp'),sameEntry(A,B,0,0,t,'hyp','hyp')))))));
lemma('scope_not_weird_zero',[],[],neg(Weird(0)),impossible);
lemma('scope_weird_pos',[n],[Weird(n)],lt(0,n),cases(lt(0,n),eq(n,0),
 absurd(mp(Weird(0),use('scope_not_weird_zero'),change(Weird,n,0,'hyp','hyp'))),pos(n)));
const F=id=>{const a=entries.get(id);return every(a.xs,impl(...a.hs,a.goal))};
lemma('scope_weird_full_bundle',[],[],conj(F('scope_weird_pos'),F('scope_not_weird_zero'),F('beta_append')),pack(use('scope_weird_pos'),use('scope_not_weird_zero'),use('beta_append')));
const proof=request('scope_weird_full_bundle'),task=['pa',proof[1],'?'];console.log('bytes',JSON.stringify(proof).length);
const worker=prover([]);try{
 if(process.env.TRIAL){const r=await worker.trials(task,[proof[2]]);console.log(JSON.stringify(r.results.map(x=>({ok:x.ok,issues:x.issues?.slice(0,3).map(({reason,path,goal,claim})=>({reason,path,goal,claim}))}))));}
 else{const r=await worker.verify(task,proof,{receiptMode:'auto',retainArtifacts:true});if(r.ok){saveResult(r,'.work/weird-subsets164/full-receipt');console.log('stock',r.evidence.sha256.task)}else{console.log(r.trial?.issues?.slice(0,4));process.exitCode=1}}
}finally{await worker.close()}
