import '../../tools/proofs.mjs';
import '../../tools/append.mjs';
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,ex,exists,gen,gens,intro,intros,pack,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,congr,lemma,apply,use,have,spec,invoke,induct,absurd,request,entries,cases,mp} from '../../tools/calculus.mjs';
import {zero,change,ne,strict,weaken,fromEq,trans,conflict,unsucc,refl} from '../../tools/order.mjs';
import {divides as D,entry as E,either,prime as Pr} from '../../tools/sequence.mjs';
import {sameEntry,readEntry} from '../../tools/entry.mjs';
import {pos} from '../../tools/divisibility.mjs';
import {bound,nonunitDvd} from '../../tools/prime.mjs';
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
const Perfect=n=>and(lt(0,n),Trace(n,n,AllStep));
const [p,j,u,w]=vars('prime i old value');
// Selection trace of every complete deterministic proper-divisor trace.
const stepYes=unpack([lt(0,i),D(i,n)],'hyp',pack('hyp','hyp',mp(Proper(n,i),left(imp(neg(Proper(n,i)),eq(y,x)),'hyp'))));
const stepNo=absurd(mp(eq(y,x),'hyp',mp(neg(Proper(n,i)),right(imp(Proper(n,i),eq(y,add(x,i))),'hyp'))));
const allAt=invoke([j,u,w],[lt(j,n),E(A,B,j,u),E(A,B,s(j),w)],AllStep(n,j,u,w),[i,x,y]);
const stepProof=gens([i,x,y],intros(3,have(AllStep(n,i,x,y),allAt,intro(cases(conj(lt(0,i),D(i,n),eq(y,add(x,i))),Proper(n,i),stepYes,stepNo)))));
lemma('scope_all_to_sel_rule',[n,A,B],[rule(n,A,B,AllStep)],rule(n,A,B,SelStep),stepProof);
lemma('scope_all_to_sel',[n,t],[Trace(n,t,AllStep)],Trace(n,t,SelStep),
 obtainAll([A,B],conj(E(A,B,0,0),rule(n,A,B,AllStep),E(A,B,n,t)),'hyp',
 unpack([E(A,B,0,0),rule(n,A,B,AllStep),E(A,B,n,t)],'hyp',witnesses([A,B],pack('hyp',apply('scope_all_to_sel_rule',[n,A,B]),'hyp')))));
lemma('scope_perfect_pseudoperfect',[n],[Perfect(n)],Pseudo(n),both(left(Trace(n,n,AllStep)),apply('scope_all_to_sel',[n,n],[right(lt(0,n))])));
const Inv=(i,x)=>and(le(x,1),imp(le(i,1),eq(x,0)));
const goal=i=>all(y,impl(le(i,p),E(A,B,i,y),Inv(i,y)));
const base=gen(y,intros(2,have(eq(y,0),sameEntry(A,B,0,y,0,'hyp','hyp'),both(change(v=>le(v,1),0,y,sym(),zero(1)),intro('hyp')))));
const iLt=lt(i,p), iLe=weaken(i,p,'hyp');
const stepClaim=invoke([j,u,w],[lt(j,p),E(A,B,j,u),E(A,B,s(j),w)],SelStep(p,j,u,w),[i,x,y],['hyp','hyp','hyp']);
const keep=change(v=>Inv(s(i),v),x,y,sym(),both('hyp',intro(mp(le(i,1), 'hyp',weaken(i,1,'hyp')))));
const iEqOne=['dne',intro(mp(eq(i,p),ne(i,p,'hyp'),nonunitDvd(p,i,'hyp','hyp','hyp')))];
const xEqZero=mp(le(i,1),'hyp',fromEq(i,1,'hyp'));
const yOne=via(add(x,i),'hyp',add(0,i),congr(v,add(v,i),x,0,'hyp'),i,use('zero_add',i),'hyp');
const selected=unpack([lt(0,i),D(i,p),eq(y,add(x,i))],mp(neg(eq(y,x)),'hyp','hyp'),
 have(eq(i,1),iEqOne,have(eq(x,0),xEqZero,have(eq(y,1),yOne,both(fromEq(y,1,'hyp'),intro(absurd(conflict(1,1,change(v=>le(s(v),1),i,1,'hyp','hyp'),refl(1)))))))));
const advance=gen(y,intros(2,have(iLt,'hyp',obtain(x,E(A,B,i,x),readEntry(A,B,i),
 unpack([le(x,1),imp(le(i,1),eq(x,0))],invoke([u],[le(i,p),E(A,B,i,u)],Inv(i,u),[x],[iLe,'hyp']),have(SelStep(p,i,x,y),stepClaim,cases(Inv(s(i),y),eq(y,x),keep,selected)))))));
lemma('scope_prime_subset_prefix',[p,A,B],[Pr(p),E(A,B,0,0),rule(p,A,B,SelStep)],all(i,goal(i)),induct(i,base,advance));
lemma('scope_prime_subset_bound',[p,t],[Pr(p),Trace(p,t,SelStep)],le(t,1),obtainAll([A,B],conj(E(A,B,0,0),rule(p,A,B,SelStep),E(A,B,p,t)),'hyp',unpack([E(A,B,0,0),rule(p,A,B,SelStep),E(A,B,p,t)],'hyp',left(imp(le(p,1),eq(t,0)),invoke([u],[le(p,p),E(A,B,p,u)],Inv(p,u),[t],[refl(p),'hyp'],spec(i,goal(i),p,apply('scope_prime_subset_prefix',[p,A,B])))))));
lemma('scope_prime_not_pseudo',[p],[Pr(p)],neg(Pseudo(p)),intro(conflict(1,p,bound(p),apply('scope_prime_subset_bound',[p,p],[ 'hyp',right(lt(0,p))]))));
lemma('scope_prime_not_weird',[p],[Pr(p)],neg(Weird(p)),intro(obtain(t,and(Trace(p,t,AllStep),lt(p,t)),left(neg(Pseudo(p)),'hyp'),unpack([Trace(p,t,AllStep),lt(p,t)],'hyp',
 conflict(1,t,trans(2,p,t,bound(p),weaken(p,t,'hyp')),apply('scope_prime_subset_bound',[p,t],['hyp',apply('scope_all_to_sel',[p,t])]))))));
const F=id=>{const a=entries.get(id);return every(a.xs,impl(...a.hs,a.goal))};
const ids=['scope_perfect_pseudoperfect','scope_prime_not_pseudo','scope_prime_not_weird','beta_append'];
lemma('scope_weird_prime_bundle',[],[],conj(...ids.map(F)),pack(...ids.map(x=>use(x))));
const proof=request('scope_weird_prime_bundle'),task=['pa',proof[1],'?'];console.log('bytes',JSON.stringify(proof).length);
const worker=prover([]);try{
 if(process.env.TRIAL){const r=await worker.trials(task,[proof[2]]);console.log(JSON.stringify(r.results.map(x=>({ok:x.ok,issues:x.issues?.slice(0,3).map(({reason,path,goal,claim})=>({reason,path,goal,claim}))}))));}
 else{const r=await worker.verify(task,proof,{receiptMode:'auto',retainArtifacts:true});if(r.ok){saveResult(r,'.work/weird-subsets164/prime-receipt');console.log('stock',r.evidence.sha256.task)}else{console.log(r.trial?.issues?.slice(0,4));process.exitCode=1}}
}finally{await worker.close()}