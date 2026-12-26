import '../../tools/proofs.mjs';
import '../../tools/append.mjs';
import {closedEq} from '../../survey/bertrand-foundations-checkpoint/bertrand-binary-arith.mjs';
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,ex,exists,gen,gens,intro,intros,pack,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,lemma,apply,use,have,spec,invoke,induct,absurd,congr,request,entries,cases,mp} from '../../tools/calculus.mjs';
import {refl,zero,fromEq,trans,conflict,change,ne,posMul,leLt,ltLe,weaken,posSucc,strict,notLe,plus,plusLt,convert} from '../../tools/order.mjs';
import {divides as D,entry as E,either} from '../../tools/sequence.mjs';
import {division as Div} from '../../tools/graphs.mjs';
import {sameR} from '../../tools/division.mjs';
import {sameEntry,readEntry} from '../../tools/entry.mjs';
import {addRightCan} from '../../tools/divisibility.mjs';
import {prover,saveResult} from '../../tools/prover.mjs';
const [n,A,B,x,y,j,u,q]=vars('n A B x y j u q');
const step=(n,i,x,y)=>either(eq(y,x),conj(lt(0,i),D(i,n),eq(y,add(x,i))));
const rule=(n,A,B)=>{const [i,x,y]=vars('i x y');return every([i,x,y],impl(lt(i,n),E(A,B,i,x),E(A,B,s(i),y),step(n,i,x,y)))};
const Trace=(n,t)=>{const [A,B]=vars('code stride');return exists([A,B],conj(E(A,B,0,0),rule(n,A,B),E(A,B,n,t)))};
const Pseudo=n=>and(lt(0,n),Trace(n,n));
const val=(t,i)=>and(le(t,i),neg(eq(add(t,4),i)));
const zeroPrefix=unpack([eq(x,0)],sameEntry(A,B,0,x,0,'hyp','hyp'),both(change(t=>le(t,0),0,x,sym(),refl(0)),intro(mp(eq(0,4),ne(0,4,witness(3)),sym(via(add(0,4),'ring',change(t=>eq(add(t,4),0),x,0,'hyp','hyp')))))));
lemma('weird_prefix_0',[A,B,x],[E(A,B,0,0),rule(70,A,B),E(A,B,0,x)],val(x,0),zeroPrefix);
let total=0;
for(let i=0;i<70;i++){
 const d=i>0&&70%i===0,T=total,U=total+(d?i:0); total=U;
 const prefix='weird_prefix_'+i, id='weird_prefix_'+(i+1);
 const bound=val(x,T), next=val(y,U);
 const lk=(a,b)=>witness(b-a-1,closedEq(add(s(a),b-a-1),b));
 const leNum=(a,b)=>witness(b-a,closedEq(add(a,b-a),b));
 const [xi,yi]=vars('rule old rule new'.replace('rule old rule new','old new')); const premise=invoke([j,xi,yi],[lt(j,70),E(A,B,j,xi),E(A,B,s(j),yi)],step(70,j,xi,yi),[i,x,y],[lk(i,70),'hyp','hyp']);
 const zeroEq=eq(y,x);
 let yes;
 if(!d){yes=change(t=>val(t,U),x,y,sym(),'hyp')}
 else {
  const bnd=trans(x,T,U,'hyp',leNum(T,U));
  // If the positive divisor is omitted, either all previous possible contributions sum to <=3,
  // or this omission is at least five and so the deficit is strictly above four.
  let noFour;
  if(U<4) {
    noFour=intro(conflict(U,4,lk(U,4),change(t=>le(4,t),add(x,4),U,'hyp',convert(4,add(x,4),add(0,4),add(x,4),plus(0,x,4,4,zero(x),refl(4)),'ring','rfl'))));
  } else {
    if(i<5) throw Error('unexpected divisor');
    const xl=plus(x,T,4,4,'hyp',refl(4));
    noFour=intro(conflict(add(x,4),U,leLt(add(x,4),add(T,4),U,xl,change(t=>lt(t,U),T+4,add(T,4),closedEq(T+4,add(T,4)),lk(T+4,U))),fromEq(U,add(x,4),sym())));
  }
  yes=change(t=>val(t,U),x,y,sym(),both(bnd,noFour));
 }
 let no;
 if(!d){
  if(i===0)no=absurd(mp(lt(0,0),use('lt_irrefl',0),left(and(D(i,70),eq(y,add(x,i))),mp(neg(zeroEq),'hyp','hyp'))));
  else {
   const r=70%i,f=Math.floor(70/i);
   const nonDvd=intro(obtain(q,eq(mul(i,q),70),'hyp',
     mp(eq(0,r),ne(0,r,lk(0,r)),sameR(70,i,q,0,f,r,both(lk(0,i),change(t=>eq(t,70),mul(i,q),add(mul(i,q),0),sym(use('add_zero',mul(i,q))),'hyp')),both(lk(r,i),closedEq(add(mul(i,f),r),70))))));
   no=absurd(mp(D(i,70),nonDvd,left(eq(y,add(x,i)),right(lt(0,i),mp(neg(zeroEq),'hyp','hyp')))));
  }
 } else{
  const bnd=change(t=>le(t,U),add(x,i),y,sym(),change(t=>le(add(x,i),t),add(T,i),U,closedEq(add(T,i),U),plus(x,T,i,i,'hyp',refl(i))));
  const noFour=intro(mp(eq(add(x,4),T),'hyp',addRightCan(add(x,4),T,i,via(add(add(x,i),4),'ring',add(y,4),congr(u,add(u,4),add(x,i),y,sym()),U,'hyp',closedEq(U,add(T,i))))));
  no=unpack([lt(0,i),D(i,70),eq(y,add(x,i))],mp(neg(zeroEq),'hyp','hyp'),both(bnd,noFour));
 }
 const proof=obtain(x,E(A,B,i,x),readEntry(A,B,i),unpack([le(x,T),neg(eq(add(x,4),T))],apply(prefix,[A,B,x]),have(step(70,i,x,y),premise,cases(next,zeroEq,yes,no))));
 lemma(id,[A,B,y],[E(A,B,0,0),rule(70,A,B),E(A,B,i+1,y)],next,proof);
}
const impossible=intro(obtainAll([A,B],conj(E(A,B,0,0),rule(70,A,B),E(A,B,70,70)),right(lt(0,70),'hyp'),unpack([E(A,B,0,0),rule(70,A,B),E(A,B,70,70)],'hyp',mp(eq(add(70,4),74),right(le(70,74),apply('weird_prefix_70',[A,B,70])),closedEq(add(70,4),74)))));
lemma('scope_weird_seventy',[],[],and(lt(70,74),neg(Pseudo(70))),both(witness(3,closedEq(add(s(70),3),74)),impossible));
const F=id=>{const a=entries.get(id);return every(a.xs,impl(...a.hs,a.goal))};
lemma('scope_weird_bundle',[],[],and(F('scope_weird_seventy'),F('beta_append')),both(use('scope_weird_seventy'),use('beta_append')));
const proof=request('scope_weird_bundle'),task=['pa',proof[1],'?'];console.log('candidate',JSON.stringify(proof).length);
const worker=prover([]);try{
 if(process.env.TRIAL){const r=await worker.trials(task,[proof[2]]);console.log(JSON.stringify(r.results.map(x=>({ok:x.ok,issues:x.issues?.slice(0,3).map(({reason,path,goal,claim})=>({reason,path,goal,claim}))}))));}
 else{const r=await worker.verify(task,proof,{receiptMode:'auto',retainArtifacts:true});if(r.ok){saveResult(r,'.work/weird-subsets164/receipt');console.log('stock',r.evidence.sha256.task)}else{console.log(r.trial?.issues?.slice(0,4));process.exitCode=1}}
}finally{await worker.close()}
