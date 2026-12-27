import '../../tools/proofs.mjs';
import '../../tools/signed-codes.mjs';
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,ex,exists,gen,gens,intro,intros,pack,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,lemma,apply,use,have,spec,invoke,induct,absurd,congr,request,entries,cases,mp,gap} from '../../tools/calculus.mjs';
import {signedEq as SE} from '../../tools/signed-codes.mjs';
import {modEq as Mnat} from '../../tools/graphs.mjs';
import {refl,zero,fromEq,trans,conflict,change,ne,posMul,leLt,ltLe,weaken,posSucc,posPred,strict,notLe,notLt,plus,plusLt,times,timesLt,convert,eqLE,unsucc,succLe,cancel,cancelLt} from '../../tools/order.mjs';
import {forward,reverse,iff} from '../../tools/divisibility.mjs';
import {prover,saveResult,installReplayArtifacts} from '../../tools/prover.mjs';
import {readFileSync} from 'node:fs';
const a=vars('ap an'),b=vars('bp bn'),x=vars('xp xn'),y=vars('yp yn'),z=vars('zp zn'),v0=vars('vp vn'),m=vars('rp rn'),c=vars('cp cn'); const [t,u,w,p,q,r,k]=vars('temp u w p q r k');
const E=(a,b)=>SE(...a,...b),A=(a,b)=>[add(a[0],b[0]),add(a[1],b[1])],Neg=a=>[a[1],a[0]],M=(a,b)=>[add(mul(a[0],b[0]),mul(a[1],b[1])),add(mul(a[1],b[0]),mul(a[0],b[1]))],Abs=a=>add(...a),NC=k=>[k,0];
const LR=(a,b)=>[add(a[0],b[1]),add(a[1],b[0])]; const R=(op,a,b)=>op(...LR(a,b));
const eSym=(a,b,p='hyp')=>apply('signed_eq_symm',[...a,...b],[p]);const eTrans=(a,b,c,p='hyp',q='hyp')=>apply('signed_eq_trans',[...a,...b,...c],[p,q]);
const relConvert=(op,L,R,L0,R0,p,l='ring',r='ring')=>op===le?convert(L,R,L0,R0,p,l,r):convert(s(L),R,s(L0),R0,p,l==='ring'?'ring':congr(t,s(t),L,L0,l),r);
const relPlus=(op,L,R,k,p='hyp')=>op===le?plus(L,R,k,k,p,refl(k)):plusLt(L,R,k,k,p,refl(k));
const relCancel=(op,L,R,k,p='hyp')=>op===le?cancel(L,R,k,p):cancelLt(L,R,k,p);
const transport=(op,side)=>{
 const [L0,R0]=side==='right'?LR(a,x):LR(x,a),[L1,R1]=side==='right'?LR(a,y):LR(y,a);
 const added=relPlus(op,L0,R0,x[1]===undefined?0:y[1]); // Add the other pair's negative coordinate.
 const l=side==='right'?'ring':via(add(a[1],add(x[1],y[0])),'ring',add(a[1],add(x[0],y[1])),congr(t,add(a[1],t),add(x[1],y[0]),add(x[0],y[1]),sym()),'ring');
 const rr=side==='right'?via(add(a[1],add(x[0],y[1])),'ring',add(a[1],add(x[1],y[0])),congr(t,add(a[1],t),add(x[0],y[1]),add(x[1],y[0])),'ring'):'ring';
 return relCancel(op,L1,R1,x[1],relConvert(op,add(L1,x[1]),add(R1,x[1]),add(L0,y[1]),add(R0,y[1]),added,l,rr));
};
for(const [tag,op] of [['le',le],['lt',lt]])for(const side of ['right','left']){
 lemma('si_'+tag+'_transport_'+side,[...a,...x,...y],[E(x,y),side==='right'?R(op,a,x):R(op,x,a)],side==='right'?R(op,a,y):R(op,y,a),transport(op,side));
}
const transportR=(op,a,x,y,e='hyp',p='hyp')=>apply('si_'+(op===le?'le':'lt')+'_transport_right',[...a,...x,...y],[e,p]);
const transportL=(op,a,x,y,e='hyp',p='hyp')=>apply('si_'+(op===le?'le':'lt')+'_transport_left',[...a,...x,...y],[e,p]);
for(const [tag,op] of [['le',le],['lt',lt]]){
 const shift=Abs(v0),[L,R0]=LR(a,b),[Ls,Rs]=LR(A(a,v0),A(b,v0));
 lemma('si_'+tag+'_shift',[...a,...b,...v0],[],iff(op(Ls,Rs),op(L,R0)),both(intro(relCancel(op,L,R0,shift,relConvert(op,add(L,shift),add(R0,shift),Ls,Rs,'hyp'))),intro(relConvert(op,Ls,Rs,add(L,shift),add(R0,shift),relPlus(op,L,R0,shift)))));
 for(const side of ['lower','upper']){
  const [l,r]=side==='lower'?LR(A(a,Neg(v0)),y):LR(y,A(a,Neg(v0))),[ll,rr]=side==='lower'?LR(a,A(y,v0)):LR(A(y,v0),a);
  lemma('si_'+tag+'_unshift_'+side,[...a,...y,...v0],[],iff(op(l,r),op(ll,rr)),both(intro(relConvert(op,ll,rr,l,r,'hyp')),intro(relConvert(op,l,r,ll,rr,'hyp'))));
 }
}
const relShift=(op,a,b,v,p='hyp')=>reverse(R(op,A(a,v),A(b,v)),R(op,a,b),use('si_'+(op===le?'le':'lt')+'_shift',...a,...b,...v),p);
const relUnshift=(op,side,a,y,v,p='hyp')=>forward(side==='lower'?R(op,A(a,Neg(v)),y):R(op,y,A(a,Neg(v))),side==='lower'?R(op,a,A(y,v)):R(op,A(y,v),a),use('si_'+(op===le?'le':'lt')+'_unshift_'+side,...a,...y,...v),p);

const [da,db,dc,du,dv]=vars('da db dc du dv'),ru=vars('up un'),rv=vars('vp2 vn2');
const S=(x,k)=>[mul(x[0],k),mul(x[1],k)];
const qLe=(a,da,b,db)=>R(le,S(a,db),S(b,da));
const rawAdd=(a,da,c,dc)=>A(S(a,dc),S(c,da));
const qAdd=(a,da,c,dc,u,du)=>E(S(u,mul(da,dc)),S(rawAdd(a,da,c,dc),du));
lemma('cloud_q_scale_eq',[...a,...b,k],[E(a,b)],E(S(a,k),S(b,k)),
 via(mul(add(a[0],b[1]),k),'ring',mul(add(a[1],b[0]),k),congr(t,mul(t,k),add(a[0],b[1]),add(a[1],b[0])),'ring'));
const scaleEq=(a,b,k,p='hyp')=>apply('cloud_q_scale_eq',[...a,...b,k],[p]);
const [lr,rr]=LR(a,b),[sl,sr]=LR(S(a,k),S(b,k));
lemma('cloud_q_scale_le',[...a,...b,k],[le(lr,rr)],le(sl,sr),
 convert(sl,sr,mul(lr,k),mul(rr,k),times(lr,rr,k,k,'hyp',refl(k))));
lemma('cloud_q_unscale_le',[...a,...b,k],[lt(0,k),le(sl,sr)],le(lr,rr),
 notLt(rr,lr,intro(conflict(mul(rr,k),mul(lr,k),timesLt(rr,lr,k,k,'hyp','hyp',refl(k)),convert(mul(lr,k),mul(rr,k),sl,sr,'hyp')))));
const scaleLe=(a,b,k,p='hyp')=>apply('cloud_q_scale_le',[...a,...b,k],[p]);
const unscaleLe=(a,b,k,h,p='hyp')=>apply('cloud_q_unscale_le',[...a,...b,k],[h,p]);
const rawA=rawAdd(a,da,c,dc),rawB=rawAdd(b,db,c,dc);
const [ql,qr]=LR(S(a,db),S(b,da));const [rl,rr2]=LR(S(rawA,db),S(rawB,da));
const common=mul(mul(Abs(c),da),db);
lemma('cloud_q_raw_add_order',[...a,...b,...c,da,db,dc],[qLe(a,da,b,db)],R(le,S(rawA,db),S(rawB,da)),
 convert(rl,rr2,add(mul(ql,dc),common),add(mul(qr,dc),common),plus(mul(ql,dc),mul(qr,dc),common,common,times(ql,qr,dc,dc,'hyp',refl(dc)),refl(common))));
const K=mul(mul(da,db),dc),D=mul(du,dv), lhs=S(ru,dv),rhs=S(rv,du),oldL=S(S(rawA,db),D),oldR=S(S(rawB,da),D),newL=S(lhs,K),newR=S(rhs,K);
const al=S(ru,mul(da,dc)),ar=S(rawA,du),bl=S(rv,mul(db,dc)),br=S(rawB,dv);
const scA=mul(db,dv),scB=mul(da,du);
const eqL=eTrans(oldL,S(ar,scA),newL,'ring',eTrans(S(ar,scA),S(al,scA),newL,eSym(S(al,scA),S(ar,scA),scaleEq(al,ar,scA)),'ring'));
const eqR=eTrans(oldR,S(br,scB),newR,'ring',eTrans(S(br,scB),S(bl,scB),newR,eSym(S(bl,scB),S(br,scB),scaleEq(bl,br,scB)),'ring'));
const rawOrder=apply('cloud_q_raw_add_order',[...a,...b,...c,da,db,dc]);
const oldOrder=scaleLe(S(rawA,db),S(rawB,da),D,rawOrder);
const newOrder=transportR(le,newL,oldR,newR,eqR,transportL(le,oldR,oldL,newL,eqL,oldOrder));
lemma('cloud_rat_add_mono',[...a,...b,...c,...ru,...rv,da,db,dc,du,dv],
 [lt(0,da),lt(0,db),lt(0,dc),lt(0,du),lt(0,dv),qLe(a,da,b,db),qAdd(a,da,c,dc,ru,du),qAdd(b,db,c,dc,rv,dv)],qLe(ru,du,rv,dv),
 unscaleLe(lhs,rhs,K,posMul(mul(da,db),dc,posMul(da,db)),newOrder));

const [acl,acr]=LR(S(ru,mul(dc,da)),S(rawAdd(c,dc,a,da),du));
lemma('cloud_q_add_comm',[...a,...c,...ru,da,dc,du],[qAdd(c,dc,a,da,ru,du)],qAdd(a,da,c,dc,ru,du),via(acl,'ring',acr,'hyp','ring'));
lemma('cloud_rat_add_left_mono',[...a,...b,...c,...ru,...rv,da,db,dc,du,dv],
 [lt(0,da),lt(0,db),lt(0,dc),lt(0,du),lt(0,dv),qLe(a,da,b,db),qAdd(c,dc,a,da,ru,du),qAdd(c,dc,b,db,rv,dv)],qLe(ru,du,rv,dv),
 apply('cloud_rat_add_mono',[...a,...b,...c,...ru,...rv,da,db,dc,du,dv],['hyp','hyp','hyp','hyp','hyp','hyp',apply('cloud_q_add_comm',[...a,...c,...ru,da,dc,du]),apply('cloud_q_add_comm',[...b,...c,...rv,db,dc,dv])]));

const [t1L,t1R]=LR(S(a,db),S(b,da)), [t2L,t2R]=LR(S(b,dc),S(c,db));
const pL=S(a,dc),pR=S(c,da),[fL,fR]=LR(pL,pR),[fls,frs]=LR(S(pL,db),S(pR,db));
const shared=mul(mul(Abs(b),da),dc);
const summed=plus(mul(t1L,dc),mul(t1R,dc),mul(t2L,da),mul(t2R,da),times(t1L,t1R,dc,dc,'hyp',refl(dc)),times(t2L,t2R,da,da,'hyp',refl(da)));
const cancelShared=cancel(mul(fL,db),mul(fR,db),shared,convert(add(mul(fL,db),shared),add(mul(fR,db),shared),add(mul(t1L,dc),mul(t2L,da)),add(mul(t1R,dc),mul(t2R,da)),summed));
lemma('cloud_rat_order_trans',[...a,...b,...c,da,db,dc],[lt(0,da),lt(0,db),lt(0,dc),qLe(a,da,b,db),qLe(b,db,c,dc)],qLe(a,da,c,dc),unscaleLe(pL,pR,db,'hyp',convert(fls,frs,mul(fL,db),mul(fR,db),cancelShared)));
const [ca,cb]=vars('castA castB');
lemma('cloud_rat_cast_inj',[ca,cb],[E(NC(ca),NC(cb))],eq(ca,cb),via(add(ca,0),'ring',add(0,cb),'hyp','ring'));
const addArgs=[...a,...b,...c,...ru,...rv,da,db,dc,du,dv],addHyp=[lt(0,da),lt(0,db),lt(0,dc),lt(0,du),lt(0,dv),qLe(a,da,b,db),qAdd(c,dc,a,da,ru,du),qAdd(c,dc,b,db,rv,dv)];
const trArgs=[...a,...b,...c,da,db,dc],trHyp=[lt(0,da),lt(0,db),lt(0,dc),qLe(a,da,b,db),qLe(b,db,c,dc)];
lemma('cloud_rat_order_foundation',[],[],conj(every(addArgs,impl(...addHyp,qLe(ru,du,rv,dv))),every(trArgs,impl(...trHyp,qLe(a,da,c,dc))),every([ca,cb],imp(E(NC(ca),NC(cb)),eq(ca,cb)))),
 pack(gens(addArgs,intros(addHyp.length,apply('cloud_rat_add_left_mono',addArgs))),gens(trArgs,intros(trHyp.length,apply('cloud_rat_order_trans',trArgs))),gens([ca,cb],intro(apply('cloud_rat_cast_inj',[ca,cb])))));
const worker=prover([]);try{for(const id of ['cloud_rat_order_foundation']){const proof=request(id),task=['pa',proof[1],'?'];console.log(id,JSON.stringify(proof).length);if(process.env.TRIAL){const r=await worker.trials(task,[proof[2]]);console.log(JSON.stringify(r.results.map(x=>({ok:x.ok,error:x.error,issues:x.issues?.slice(0,8).map(({reason,path,goal,claim})=>({reason,path,goal,claim}))}))));continue}let avail;do{avail=Number(readFileSync('/proc/meminfo','utf8').match(/MemAvailable:\s+(\d+)/)[1]);if(avail<4500000)await new Promise(r=>setTimeout(r,15000));}while(avail<4500000);const res=await worker.verify(task,proof,{receiptMode:'auto',retainArtifacts:true});if(!res.ok){console.log(res.trial?.issues?.slice(0,4));process.exitCode=1;break}const out='.work/rat-class-foundation/'+id; saveResult(res,out);console.log('retained',installReplayArtifacts(res,out));console.log('stock',res.evidence.sha256.task)}}finally{await worker.close()}
