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
const Dvd=(m,y)=>{const c=vars('divP divN');return exists(c,E(y,M(m,c)))};
const Mod=(m,x,v)=>{const c=vars('congP congN');return exists(c,E(x,A(v,M(m,c))))};
const I=(op1,op2,a,b,x)=>and(R(op1,a,x),R(op2,x,b));
const MapI=(op1,op2,a,b,m,v,x)=>{const y=vars('transP transN');return exists(y,conj(I(op1,op2,A(a,Neg(v)),A(b,Neg(v)),y),Dvd(m,y),E(x,A(y,v))))};
const addCon=(a,b,c)=>via(add(add(a[0],a[1]),add(b[0],c[1])),'ring',add(add(a[0],a[1]),add(b[1],c[0])),congr(t,add(add(a[0],a[1]),t),add(b[0],c[1]),add(b[1],c[0])),'ring');
lemma('si_add_congr_right',[...a,...b,...c],[E(b,c)],E(A(a,b),A(a,c)),addCon(a,b,c));
const extractD=(m,x,v)=>obtainAll(c,E(x,A(v,M(m,c))),'hyp',witnesses(c,via(add(x[0],add(v[1],M(m,c)[1])),'ring',add(x[1],add(v[0],M(m,c)[0])),'hyp','ring')));
// E(A(x,Neg(v)),M(m,c)) has exactly the balanced equation from E(x,A(v,M(m,c))).
const addCong=(a,b,c,p='hyp')=>apply('si_add_congr_right',[...a,...b,...c],[p]);
for(const [tag,op1,op2] of [['ico',le,lt],['ioc',lt,le]]){
 const y0=A(x,Neg(v0));const lp=and(I(op1,op2,a,b,x),Mod(m,x,v0)),rp=MapI(op1,op2,a,b,m,v0,x);
 const fwd=unpack([I(op1,op2,a,b,x),Mod(m,x,v0)],'hyp',unpack([R(op1,a,x),R(op2,x,b)],'hyp',witnesses(y0,pack(both(relShift(op1,a,x,Neg(v0)),relShift(op2,x,b,Neg(v0))),extractD(m,x,v0),'ring'))));
 const intervalBack=both(transportR(op1,a,A(y,v0),x,eSym(x,A(y,v0)),relUnshift(op1,'lower',a,y,v0)),transportL(op2,b,A(y,v0),x,eSym(x,A(y,v0)),relUnshift(op2,'upper',b,y,v0)));
 const modBack=obtainAll(c,E(y,M(m,c)),'hyp',witnesses(c,eTrans(x,A(y,v0),A(v0,M(m,c)),'hyp',eTrans(A(y,v0),A(v0,y),A(v0,M(m,c)),'ring',addCong(v0,y,M(m,c))))));
 const back=obtainAll(y,conj(I(op1,op2,A(a,Neg(v0)),A(b,Neg(v0)),y),Dvd(m,y),E(x,A(y,v0))),'hyp',unpack([I(op1,op2,A(a,Neg(v0)),A(b,Neg(v0)),y),Dvd(m,y),E(x,A(y,v0))],'hyp',unpack([R(op1,A(a,Neg(v0)),y),R(op2,y,A(b,Neg(v0)))],'hyp',both(intervalBack,modBack))));
 lemma('si_'+tag+'_translate',[...a,...b,...m,...v0,...x],[],iff(lp,rp),both(intro(fwd),intro(back)));
}
const [na,nb,nm,nv]=vars('aNat bNat mNat vNat');
const castI=(op1,op2,a,b,x)=>and(op1(a,x),op2(x,b));
const natModToSigned=(m,k,v)=>obtainAll([u,w],eq(add(k,mul(m,u)),add(v,mul(m,w))),'hyp',witnesses([w,u],via(add(k,mul(m,u)),'ring',add(v,mul(m,w)),'hyp','ring')));
const signedModToNat=(m,k,v)=>witnesses([c[1],c[0]],via(add(k,add(add(mul(m,c[1]),mul(0,c[0])),0)),'ring',add(k,A(NC(v),M(NC(m),c))[1]),'ring',add(0,A(NC(v),M(NC(m),c))[0]),'hyp','ring'));
for(const [tag,op1,op2] of [['ico',le,lt],['ioc',lt,le]]){
 const lhs=ex(k,conj(castI(op1,op2,na,nb,k),Mnat(nm,k,nv),E(x,NC(k)))),rhs=and(I(op1,op2,NC(na),NC(nb),x),Mod(NC(nm),x,NC(nv)));
 const toSigned=(op,a,b,p='hyp')=>relConvert(op,...LR(NC(a),NC(b)),a,b,p);
 const toNat=(op,a,b,p='hyp')=>relConvert(op,a,b,...LR(NC(a),NC(b)),p);
 const castBounds=both(transportR(op1,NC(na),NC(k),x,eSym(x,NC(k)),toSigned(op1,na,k)),transportL(op2,NC(nb),NC(k),x,eSym(x,NC(k)),toSigned(op2,k,nb)));
 const castMod=obtainAll([u,w],E(NC(k),A(NC(nv),M(NC(nm),[u,w]))),natModToSigned(nm,k,nv),witnesses([u,w],eTrans(x,NC(k),A(NC(nv),M(NC(nm),[u,w])))));
 const fwd=obtain(k,conj(castI(op1,op2,na,nb,k),Mnat(nm,k,nv),E(x,NC(k))),'hyp',unpack([castI(op1,op2,na,nb,k),Mnat(nm,k,nv),E(x,NC(k))],'hyp',unpack([op1(na,k),op2(k,nb)],'hyp',both(castBounds,castMod))));
 const nonneg=trans(x[1],add(na,x[1]),x[0],convert(x[1],add(na,x[1]),add(0,x[1]),add(na,x[1]),plus(0,na,x[1],x[1],zero(na),refl(x[1]))),convert(add(na,x[1]),x[0],add(na,x[1]),add(0,x[0]),op1===le?'hyp':weaken(add(na,x[1]),add(0,x[0]),'hyp')));
 const natBounds=both(toNat(op1,na,k,transportR(op1,NC(na),x,NC(k))),toNat(op2,k,nb,transportL(op2,NC(nb),x,NC(k))));
 const natMod=obtainAll(c,E(x,A(NC(nv),M(NC(nm),c))),'hyp',have(E(NC(k),A(NC(nv),M(NC(nm),c))),eTrans(NC(k),x,A(NC(nv),M(NC(nm),c)),eSym(x,NC(k)),'hyp'),signedModToNat(nm,k,nv)));
 const witnessNat=have(E(x,NC(k)),via(x[0],'ring',add(x[1],k),sym(),'ring'),witness(k,pack(natBounds,natMod,'hyp')));
 const back=unpack([I(op1,op2,NC(na),NC(nb),x),Mod(NC(nm),x,NC(nv))],'hyp',unpack([R(op1,NC(na),x),R(op2,x,NC(nb))],'hyp',gap(k,x[1],x[0],witnessNat,nonneg)));
 lemma('si_nat_'+tag+'_cast',[na,nb,nm,nv,...x],[],iff(lhs,rhs),both(intro(fwd),intro(back)));
}

for(const [tag,op1,op2] of [['ico',le,lt],['ioc',lt,le]]){
 const lp=and(I(op1,op2,a,b,x),Dvd(m,x));
 const rhs=exists(y,conj(I(op1,op2,a,b,M(m,y)),E(x,M(m,y))));
 const fwd=unpack([I(op1,op2,a,b,x),Dvd(m,x)],'hyp',unpack([R(op1,a,x),R(op2,x,b)],'hyp',obtainAll(c,E(x,M(m,c)),'hyp',witnesses(c,both(both(transportR(op1,a,x,M(m,c)),transportL(op2,b,x,M(m,c))),'hyp')))));
 const back=obtainAll(y,and(I(op1,op2,a,b,M(m,y)),E(x,M(m,y))),'hyp',unpack([I(op1,op2,a,b,M(m,y)),E(x,M(m,y))],'hyp',unpack([R(op1,a,M(m,y)),R(op2,M(m,y),b)],'hyp',both(both(transportR(op1,a,M(m,y),x,eSym(x,M(m,y))),transportL(op2,b,M(m,y),x,eSym(x,M(m,y)))),witnesses(y,'hyp')))));
 lemma('si_'+tag+'_divscale',[...a,...b,...m,...x],[R(lt,NC(0),m)],iff(lp,rhs),both(intro(fwd),intro(back)));
}
const worker=prover([]);try{for(const id of ['si_ico_divscale','si_ioc_divscale']){const proof=request(id),task=['pa',proof[1],'?'];console.log(id,JSON.stringify(proof).length);if(process.env.TRIAL){const r=await worker.trials(task,[proof[2]]);console.log(JSON.stringify(r.results.map(x=>({ok:x.ok,error:x.error,issues:x.issues?.slice(0,8).map(({reason,path,goal,claim})=>({reason,path,goal,claim}))}))));continue}let avail;do{avail=Number(readFileSync('/proc/meminfo','utf8').match(/MemAvailable:\s+(\d+)/)[1]);if(avail<4500000)await new Promise(r=>setTimeout(r,15000));}while(avail<4500000);const res=await worker.verify(task,proof,{receiptMode:'auto',retainArtifacts:true});if(!res.ok){console.log(res.trial?.issues?.slice(0,4));process.exitCode=1;break}const out='.work/interval/'+id; saveResult(res,out);console.log('retained',installReplayArtifacts(res,out));console.log('stock',res.evidence.sha256.task)}}finally{await worker.close()}
