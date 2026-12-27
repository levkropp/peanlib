import '../../tools/proofs.mjs';
import '../../tools/signed-codes.mjs';
import {vars,lemma,apply,use,request,neg,eq,le,lt,and,conj,all,every,gens,intros,add,mul,s,have,via,sym,absurd,intro,mp,both,imp,ex,witness,gap,cases,congr,obtain,pack} from '../../tools/calculus.mjs';
import {signedEq as SE} from '../../tools/signed-codes.mjs';
import {refl,zero,plus,times,timesLt,plusLt,cancel,convert,eqLE,notLe,notLt,leLt,trans,fromEq,posSucc,ne,strict,weaken,opposite,posPred,change} from '../../tools/order.mjs';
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

const [u,v,w]=vars('u v w');
lemma('ring_nat_order_add',[u,v,w],[],iff(le(u,v),le(add(u,w),add(v,w))),both(intro(plus(u,v,w,w,'hyp',refl(w))),intro(cancel(u,v,w))));
lemma('ring_nat_cancel_mul',[u,v,w],[neg(eq(w,0)),eq(mul(u,w),mul(v,w))],eq(u,v),mulCancel(u,v,w));
lemma('ring_nat_mul_pos',[u,v,w],[lt(0,w),lt(u,v)],lt(mul(u,w),mul(v,w)),timesLt(u,v,w,w,'hyp','hyp',refl(w)));
const zn=neg(eq(0,1)),base=le(0,1);
const natAdd=every([u,v,w],iff(le(u,v),le(add(u,w),add(v,w))));
const natStrict=every([u,v,w],imp(lt(0,w),imp(lt(u,v),lt(mul(u,w),mul(v,w)))));
const natCancel=every([u,v,w],imp(neg(eq(w,0)),imp(eq(mul(u,w),mul(v,w)),eq(u,v))));
lemma('cloud_nat_ring_bundle',[],[],conj(base,zn,natAdd,natStrict,natCancel),
 pack(zero(1),ne(0,1,posSucc(0)),gens([u,v,w],use('ring_nat_order_add',u,v,w)),gens([u,v,w],intros(2,apply('ring_nat_mul_pos',[u,v,w]))),gens([u,v,w],intros(2,apply('ring_nat_cancel_mul',[u,v,w])))));
const [ml,mr]=LR(M(a,c),M(b,c)),cp=c[0],cn=c[1];
const posK=have(neg(eq(k,0)),intro(absurd(mp(eq(cn,cp),ne(cn,cp),via(add(cn,0),'ring',add(cn,k),congr(t,add(cn,t),0,k,sym()),'hyp')))),pos(k));
const liftMul=timesLt(l,r,k,k,'hyp',posK,refl(k));
const pcommon=mul(cn,add(l,r));
const fL=add(mul(add(cn,k),l),mul(cn,r)), fR=add(mul(add(cn,k),r),mul(cn,l));
const lifted=plusLt(mul(l,k),mul(r,k),pcommon,pcommon,liftMul,refl(pcommon));
const withGap=convert(s(fL),fR,s(add(mul(l,k),pcommon)),add(mul(r,k),pcommon),lifted);
const cL=add(mul(cp,l),mul(cn,r)),cR=add(mul(cp,r),mul(cn,l));
const cLift=have(lt(fL,fR),withGap,change(t=>lt(add(mul(t,l),mul(cn,r)),add(mul(t,r),mul(cn,l))),add(cn,k),cp,'hyp','hyp'));
lemma('cloud_int_mul_pos',[...a,...b,...c],[lt(cn,cp),lt(l,r)],lt(ml,mr),
 gap(k,cn,cp,convert(s(ml),mr,s(cL),cR,cLift),weaken(cn,cp)));
const intAdd=every([...a,...b,...c],iff(le(l,r),le(ls,rs)));
const intStrict=every([...a,...b,...c],imp(lt(cn,cp),imp(lt(l,r),lt(ml,mr))));
const intCancel=every([...a,...b,...c],imp(nz,imp(h,target)));
lemma('cloud_int_ring_bundle',[],[],conj(base,zn,intAdd,intStrict,intCancel),
 pack(zero(1),ne(0,1,posSucc(0)),gens([...a,...b,...c],use('cloud_int_add_order',...a,...b,...c)),gens([...a,...b,...c],intros(2,apply('cloud_int_mul_pos',[...a,...b,...c]))),gens([...a,...b,...c],intros(2,apply('cloud_int_nonzero_cancel',[...a,...b,...c])))));
lemma('cloud_nat_cast_inj',[u,v],[E(NC(u),NC(v))],eq(u,v),via(add(u,0),'ring',add(0,v),'hyp','ring'));
const worker=prover([]);try{for(const id of ['cloud_nat_ring_bundle','cloud_int_ring_bundle','cloud_nat_cast_inj']){const proof=request(id),task=['pa',proof[1],'?'];console.log(id,JSON.stringify(proof).length);if(process.env.TRIAL){const r=await worker.trials(task,[proof[2]]);console.log(JSON.stringify(r.results.map(x=>({ok:x.ok,error:x.error,issues:x.issues?.slice(0,8).map(({reason,path,goal,claim})=>({reason,path,goal,claim}))}))));continue}let avail;do{avail=Number(readFileSync('/proc/meminfo','utf8').match(/MemAvailable:\s+(\d+)/)[1]);if(avail<4500000)await new Promise(r=>setTimeout(r,15000))}while(avail<4500000);const res=await worker.verify(task,proof,{receiptMode:'auto',retainArtifacts:true});if(!res.ok){console.log(res.trial?.issues?.slice(0,4));process.exitCode=1;break}const out='.work/classarith4/'+id;saveResult(res,out);console.log('retained',installReplayArtifacts(res,out));console.log('stock',res.evidence.sha256.task)}}finally{await worker.close()}
