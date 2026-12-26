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
const Never=n=>{const t=v('candidate sum');return all(t,imp(Trace(n,t,SelStep),neg(eq(t,n))))};
const Either=n=>either(eq(n,0),Never(n));
const forwards=intros(2,gen(t,intros(2,mp(Pseudo(n),'hyp',both(pos(n),change(a=>Trace(n,a,SelStep),t,n,'hyp','hyp'))))));
const backwards=intros(2,unpack([lt(0,n),Trace(n,n,SelStep)],'hyp',
 mp(eq(n,n),invoke([t],[Trace(n,t,SelStep)],neg(eq(t,n)),[n],['hyp'],mp(neg(eq(n,0)),'hyp',intro(mp(eq(0,n),ne(0,n,'hyp'),sym())))),'rfl')));
lemma('scope_pseudo_complement',[n],[],and(imp(neg(Pseudo(n)),Either(n)),imp(Either(n),neg(Pseudo(n)))),both(forwards,backwards));
const F=id=>{const a=entries.get(id);return every(a.xs,impl(...a.hs,a.goal))};
lemma('scope_pseudo_complement_bundle',[],[],and(F('scope_pseudo_complement'),F('beta_append')),both(use('scope_pseudo_complement'),use('beta_append')));
const proof=request('scope_pseudo_complement_bundle'),task=['pa',proof[1],'?'];console.log('bytes',JSON.stringify(proof).length);
const worker=prover([]);try{
 if(process.env.TRIAL){const r=await worker.trials(task,[proof[2]]);console.log(JSON.stringify(r.results.map(x=>({ok:x.ok,issues:x.issues?.slice(0,3).map(({reason,path,goal,claim})=>({reason,path,goal,claim}))}))));}
 else{const r=await worker.verify(task,proof,{receiptMode:'auto',retainArtifacts:true});if(r.ok){saveResult(r,'.work/weird-subsets164/complement-receipt');console.log('stock',r.evidence.sha256.task)}else{console.log(r.trial?.issues?.slice(0,4));process.exitCode=1}}
}finally{await worker.close()}