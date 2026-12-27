import '../../tools/proofs.mjs';
import '../../tools/signed-codes.mjs';
import {vars,v,lemma,apply,use,request,neg,eq,le,lt,add,mul,s,have,via,sym,absurd,intro,mp,both,imp,ex,witness,gap,cases,congr,obtain} from '../../tools/calculus.mjs';
import {signedEq as SE} from '../../tools/signed-codes.mjs';
import {refl,zero,plus,times,cancel,convert,eqLE,notLe,notLt,leLt,trans,fromEq,posSucc,strict,weaken,opposite,posPred,change} from '../../tools/order.mjs';
import {pos,iff,addCan} from '../../tools/divisibility.mjs';
import {mulCancel} from '../../tools/mod-cancel.mjs';
import {prover,saveResult,installReplayArtifacts} from '../../tools/prover.mjs';
import {readFileSync} from 'node:fs';
const a=vars('ap an'),b=vars('bp bn'),c=vars('cp cn'),[k,t]=vars('gap t');
const E=(a,b)=>SE(...a,...b),A=(a,b)=>[add(a[0],b[0]),add(a[1],b[1])],M=(a,b)=>[add(mul(a[0],b[0]),mul(a[1],b[1])),add(mul(a[1],b[0]),mul(a[0],b[1]))],NC=k=>[k,0];
const LR=(a,b)=>[add(a[0],b[1]),add(a[1],b[0])];const [l,r]=LR(a,b),[ls,rs]=LR(A(a,c),A(b,c)),off=add(c[0],c[1]);
lemma('cloud_int_add_order',[...a,...b,...c],[],iff(le(l,r),le(ls,rs)),
 both(intro(convert(ls,rs,add(l,off),add(r,off),plus(l,r,off,off,'hyp',refl(off)))),intro(cancel(l,r,off,convert(add(l,off),add(r,off),ls,rs,'hyp')))));
const nz=neg(E(c,NC(0))),h=E(M(a,c),M(b,c)),target=E(a,b);
const f=(x,y)=>eq(add(mul(x,l),mul(y,r)),add(mul(x,r),mul(y,l)));
const bal=via(add(M(a,c)[0],M(b,c)[1]),'ring',add(M(a,c)[1],M(b,c)[0]),'hyp','ring');
const nzForward=intro(absurd(mp(E(c,NC(0)),'hyp',via(c[0],'ring',add(c[1],k),sym(),add(c[1],0),congr(t,add(c[1],t),k,0),'ring'))));
const nzBackward=intro(absurd(mp(E(c,NC(0)),'hyp',via(add(c[0],0),'ring',add(c[0],k),congr(t,add(c[0],t),0,k,sym()),c[1],'hyp','ring'))));
const forward=have(neg(eq(k,0)),nzForward,have(f(c[0],c[1]),bal,have(f(add(c[1],k),c[1]),change(t=>f(t,c[1]),c[0],add(c[1],k),sym(),'hyp'),
 have(eq(mul(l,k),mul(r,k)),addCan(mul(l,k),mul(r,k),mul(c[1],add(l,r)),via(add(mul(add(c[1],k),l),mul(c[1],r)),'ring',add(mul(add(c[1],k),r),mul(c[1],l)),'hyp','ring')),mulCancel(l,r,k)))));
const backward=have(neg(eq(k,0)),nzBackward,have(f(c[0],c[1]),bal,have(f(c[0],add(c[0],k)),change(t=>f(c[0],t),c[1],add(c[0],k),sym(),'hyp'),
 have(eq(mul(l,k),mul(r,k)),addCan(mul(l,k),mul(r,k),mul(c[0],add(l,r)),via(add(mul(c[0],r),mul(add(c[0],k),l)),'ring',add(mul(c[0],l),mul(add(c[0],k),r)),sym(),'ring')),mulCancel(l,r,k)))));
lemma('cloud_int_nonzero_cancel',[...a,...b,...c],[nz,h],target,cases(target,le(c[1],c[0]),gap(k,c[1],c[0],forward),gap(k,c[0],c[1],backward,opposite(c[1],c[0]))));
lemma('cloud_zero_le_one',[],[],le(0,1),zero(1));
const worker=prover([]);try{for(const id of ['cloud_int_add_order','cloud_int_nonzero_cancel','cloud_zero_le_one']){const proof=request(id),task=['pa',proof[1],'?'];console.log(id,JSON.stringify(proof).length);if(process.env.TRIAL){const r=await worker.trials(task,[proof[2]]);console.log(JSON.stringify(r.results.map(x=>({ok:x.ok,error:x.error,issues:x.issues?.slice(0,8).map(({reason,path,goal,claim})=>({reason,path,goal,claim}))}))));continue}let avail;do{avail=Number(readFileSync('/proc/meminfo','utf8').match(/MemAvailable:\s+(\d+)/)[1]);if(avail<4500000)await new Promise(r=>setTimeout(r,15000))}while(avail<4500000);const res=await worker.verify(task,proof,{receiptMode:'auto',retainArtifacts:true});if(!res.ok){console.log(res.trial?.issues?.slice(0,4));process.exitCode=1;break}const out='.work/classarith3/'+id;saveResult(res,out);console.log('retained',installReplayArtifacts(res,out));console.log('stock',res.evidence.sha256.task)}}finally{await worker.close()}
