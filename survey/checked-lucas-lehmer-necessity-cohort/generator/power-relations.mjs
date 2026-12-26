import '../../tools/proofs.mjs';import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,ex,exists,gen,gens,intro,intros,mp,ap,pack,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr,request,entries,replace} from '../../tools/calculus.mjs';import {refl,zero,weaken,fromEq,strict,change,posSucc,ne,conflict,plus,posMul,posPred} from '../../tools/order.mjs';import {power as P,modEq as M} from '../../tools/graphs.mjs';import {readPower,samePower} from '../../tools/recursion.mjs';import {zeroPower,stepPower,nextPower,powerValue,setPower,peelPower} from '../../tools/power.mjs';import {msym,mtrans,changeM} from '../../tools/modular.mjs';import {Trace,Step,Pair,Bound,gBase,hBase,uniqGoal} from './pair-common.mjs';import {prover,saveResult} from '../../tools/prover.mjs';
const [q,n,k,x,y,a,b,c,d,e,f,u,w,z,t,r,i,j,g,h,X,Y,A,B,C,D,E,Z,I,J,K,R,T,U,W]=vars('q n k x y a b c d e f u w z t r i j g h X Y A B C D E Z I J K R T U W');
const tr=(q,g,h,n,x,y)=>replace(Trace(q,n,x,y),new Map([[gBase,g],[hBase,h]]));
const readTr=(q,g,h,n,x,y,body,p='hyp')=>obtainAll([x,y],tr(q,g,h,n,x,y),spec(I,exists([J,K],tr(q,g,h,I,J,K)),n,apply('llg_trace_total',[q,g,h],[p])),body);
const mR=(a,b)=>add(mul(mul(3,1),b),mul(0,a));
const step=(q,g,h,n,x,y,a,b)=>right(Bound(q,a,b),apply('llg_trace_at_succ',[q,g,h,n,x,y,a,b]));
const stA=(g,h,a,b)=>add(mul(g,a),mul(mul(3,h),b)),stB=(g,h,a,b)=>add(mul(h,a),mul(g,b));
const fst=(q,g,h,n,x,y,a,b)=>left(M(q,stB(g,h,x,y),b),step(q,g,h,n,x,y,a,b));const snd=(q,g,h,n,x,y,a,b)=>right(M(q,stA(g,h,x,y),a),step(q,g,h,n,x,y,a,b));
const mr=(q,x)=>use('nat_mod_eq_refl',q,x),ma=(q,x,y,u,w,h,k)=>apply('nat_mod_eq_add',[q,x,y,u,w],[h,k]),mm=(q,x,y,u,w,h,k)=>apply('nat_mod_eq_mul',[q,x,y,u,w],[h,k]),ms=(q,x,y,h)=>msym(q,x,y,h),mc=(q,x,y,z,h,k)=>mtrans(q,x,y,z,h,k),scale=(q,x,y,f,h)=>mm(q,f,f,x,y,mr(q,f),h);
const modEq=(q,a,b,h)=>changeM(q,a,b,a,a,mr(q,a),'rfl',h);
const twice=k=>mul(2,k);
const evenProp=k=>every([Z,X,Y],impl(P(3,k,Z),tr(q,0,1,twice(k),X,Y),and(M(q,X,Z),M(q,Y,0))));
const oddProp=k=>every([Z,X,Y],impl(P(3,k,Z),tr(q,0,1,s(twice(k)),X,Y),and(M(q,X,0),M(q,Y,Z))));
const trZero=apply('llg_trace_zero',[q,0,1,x,y],[change(j=>tr(q,0,1,j,x,y),twice(0),0,'ring','hyp')]);const pz=zeroPower(3,z);
const baseEven=gens([z,x,y],intros(2,both(changeM(q,x,z,1,1,mr(q,1),sym(left(eq(y,0),trZero)),sym(pz)),changeM(q,y,0,0,0,mr(q,0),sym(right(eq(x,1),trZero)),'rfl'))));
function oddFromEven(k,evenResult){const now=step(q,0,1,twice(k),a,b,x,y);const first=changeM(q,x,mul(3,b),x,stA(0,1,a,b),ms(q,stA(0,1,a,b),x,left(M(q,stB(0,1,a,b),y),now)),'rfl','ring');const second=changeM(q,y,a,y,stB(0,1,a,b),ms(q,stB(0,1,a,b),y,right(M(q,stA(0,1,a,b),x),now)),'rfl','ring');return both(mc(q,x,mul(3,b),0,first,changeM(q,mul(3,b),0,mul(3,b),mul(3,0),scale(q,b,0,3,right(M(q,a,z),evenResult)),'rfl','ring')),mc(q,y,a,z,second,left(M(q,b,0),evenResult)));}

const prevEven=invoke([Z,X,Y],[P(3,k,Z),tr(q,0,1,twice(k),X,Y)],and(M(q,X,Z),M(q,Y,0)),[r,c,d]);
const evenTr=change(j=>tr(q,0,1,j,x,y),twice(s(k)),s(s(twice(k))),'ring','hyp');
const middle=oddFromEven(k,prevEven); // oddFromEven expects actual binders a,b,x,y,z; specialize helper through a standalone certified lemma instead.
lemma('llg_root_odd_from_even',[q,k,z,x,y,a,b],[tr(q,0,1,twice(k),a,b),tr(q,0,1,s(twice(k)),x,y),and(M(q,a,z),M(q,b,0))],and(M(q,x,0),M(q,y,z)),oddFromEven(k,'hyp'));
const mid=apply('llg_root_odd_from_even',[q,k,r,a,b,c,d],['hyp','hyp',prevEven]);
const pStep=right(Bound(q,x,y),apply('llg_trace_at_succ',[q,0,1,s(twice(k)),a,b,x,y],['hyp',evenTr]));
const newFirst=changeM(q,x,mul(3,b),x,stA(0,1,a,b),ms(q,stA(0,1,a,b),x,left(M(q,stB(0,1,a,b),y),pStep)),'rfl','ring');
const newSecond=changeM(q,y,a,y,stB(0,1,a,b),ms(q,stB(0,1,a,b),y,right(M(q,stA(0,1,a,b),x),pStep)),'rfl','ring');
const toZ=changeM(q,mul(3,b),z,mul(3,b),mul(3,r),scale(q,b,r,3,right(M(q,a,0),mid)),'rfl',via(mul(r,3),'ring',sym()));
const advance=gens([z,x,y],intros(2,peelPower(3,k,z,r,readTr(q,0,1,twice(k),c,d,readTr(q,0,1,s(twice(k)),a,b,both(mc(q,x,mul(3,b),z,newFirst,toZ),mc(q,y,a,0,newSecond,left(M(q,b,r),mid))))))));
lemma('scope_ll_root_even',[q],[lt(0,q)],all(k,evenProp(k)),induct(k,baseEven,advance));
const evenResult=invoke([Z,X,Y],[P(3,k,Z),tr(q,0,1,twice(k),X,Y)],and(M(q,X,Z),M(q,Y,0)),[z,a,b],['hyp','hyp'],spec(I,evenProp(I),k,apply('scope_ll_root_even',[q])));
lemma('scope_ll_root_odd',[q,k,z,x,y],[lt(0,q),P(3,k,z),tr(q,0,1,s(twice(k)),x,y)],and(M(q,x,0),M(q,y,z)),readTr(q,0,1,twice(k),a,b,apply('llg_root_odd_from_even',[q,k,z,x,y,a,b],['hyp','hyp',evenResult])));
const scaleProp=k=>every([Z,X,Y,A,B],impl(P(2,k,Z),tr(q,1,1,twice(k),X,Y),tr(q,2,1,k,A,B),and(M(q,X,mul(Z,A)),M(q,Y,mul(Z,B)))));
const zero1=apply('llg_trace_zero',[q,1,1,x,y],[change(j=>tr(q,1,1,j,x,y),twice(0),0,'ring','hyp')]),zero2=apply('llg_trace_zero',[q,2,1,a,b]);
const z0=zeroPower(2,z);
const scaledBase=gens([z,x,y,a,b],intros(3,both(changeM(q,x,mul(z,a),1,1,mr(q,1),sym(left(eq(y,0),zero1)),via(mul(1,1),'ring',mul(z,1),congr(j,mul(j,1),1,z,sym(z0)),congr(j,mul(z,j),1,a,sym(left(eq(b,0),zero2))))),changeM(q,y,mul(z,b),0,0,mr(q,0),sym(right(eq(x,1),zero1)),via(mul(z,0),'ring',congr(j,mul(z,j),0,b,sym(right(eq(a,1),zero2))))))));
const prev=invoke([Z,X,Y,A,B],[P(2,k,Z),tr(q,1,1,twice(k),X,Y),tr(q,2,1,k,A,B)],and(M(q,X,mul(Z,A)),M(q,Y,mul(Z,B))),[r,c,d,e,f]);
const zStep1=step(q,1,1,twice(k),c,d,g,h);const zStep2=right(Bound(q,x,y),apply('llg_trace_at_succ',[q,1,1,s(twice(k)),g,h,x,y],['hyp',change(j=>tr(q,1,1,j,x,y),twice(s(k)),s(s(twice(k))),'ring','hyp')]));const oStep=step(q,2,1,k,e,f,a,b);
const relA=(g,h)=>stA(1,1,g,h),relB=(g,h)=>stB(1,1,g,h);
const midA=left(M(q,relB(c,d),h),zStep1),midB=right(M(q,relA(c,d),g),zStep1);
const beforeA=changeM(q,x,relA(g,h),x,relA(g,h),ms(q,relA(g,h),x,left(M(q,relB(g,h),y),zStep2)),'rfl','rfl'),beforeB=ms(q,relB(g,h),y,right(M(q,relA(g,h),x),zStep2));
function twiceZ(im){const raw=im?relB(g,h):relA(g,h);const out=im?y:x;const doubled=im?mul(2,stB(2,1,c,d)):mul(2,stA(2,1,c,d));const underlying=im?stB(2,1,c,d):stA(2,1,c,d);const targetRaw=im?stB(2,1,e,f):stA(2,1,e,f);const o=im?b:a;
 const midCong=ma(q,mul(1,g),mul(1,relA(c,d)),im?mul(1,h):mul(mul(3,1),h),im?mul(1,relB(c,d)):mul(mul(3,1),relB(c,d)),scale(q,g,relA(c,d),1,ms(q,relA(c,d),g,midA)),scale(q,h,relB(c,d),im?1:mul(3,1),ms(q,relB(c,d),h,midB)));
 const toDouble=changeM(q,raw,doubled,mul(1,g)===raw?raw:add(mul(1,g),im?mul(1,h):mul(mul(3,1),h)),add(mul(1,relA(c,d)),im?mul(1,relB(c,d)):mul(mul(3,1),relB(c,d))),midCong,'ring','ring');
 const coeffC=im?1:2,coeffD=im?2:3;
 const sub=ma(q,mul(coeffC,c),mul(coeffC,mul(r,e)),mul(coeffD,d),mul(coeffD,mul(r,f)),scale(q,c,mul(r,e),coeffC,left(M(q,d,mul(r,f)),prev)),scale(q,d,mul(r,f),coeffD,right(M(q,c,mul(r,e)),prev)));
 const toScaled=changeM(q,underlying,mul(r,targetRaw),add(mul(coeffC,c),mul(coeffD,d)),add(mul(coeffC,mul(r,e)),mul(coeffD,mul(r,f))),sub,'ring','ring');
 const dbl=scale(q,underlying,mul(r,targetRaw),2,toScaled);
 const last=scale(q,targetRaw,o,mul(2,r),im?right(M(q,stA(2,1,e,f),a),oStep):left(M(q,stB(2,1,e,f),b),oStep));
 const final=changeM(q,mul(2,mul(r,targetRaw)),mul(z,o),mul(mul(2,r),targetRaw),mul(mul(2,r),o),last,'ring',congr(j,mul(j,o),mul(2,r),z,via(mul(r,2),'ring',sym())));
 return mc(q,out,raw,mul(z,o),im?beforeB:beforeA,mc(q,raw,doubled,mul(z,o),toDouble,mc(q,doubled,mul(2,mul(r,targetRaw)),mul(z,o),dbl,final)));
}
const scaledAdvance=gens([z,x,y,a,b],intros(3,peelPower(2,k,z,r,readTr(q,1,1,twice(k),c,d,readTr(q,2,1,k,e,f,readTr(q,1,1,s(twice(k)),g,h,both(twiceZ(false),twiceZ(true))))))));
lemma('scope_ll_scaled_pair_power',[q],[lt(0,q)],all(k,scaleProp(k)),induct(k,scaledBase,scaledAdvance));
const Fm=id=>{let rr=entries.get(id);return every(rr.xs,impl(...rr.hs,rr.goal))};const names=['scope_ll_root_odd','scope_ll_scaled_pair_power'];lemma('scope_ll_power_relations',[],[],conj(...names.map(Fm)),pack(...names.map(id=>use(id))));const proof=request('scope_ll_power_relations'),task=['pa',proof[1],'?'];console.log('candidate bytes',JSON.stringify(proof).length);const worker=prover([]);try{if(process.env.TRIAL){const result=await worker.trials(task,[proof[2]]);console.log(JSON.stringify(result.results.map(r=>({ok:r.ok,issues:r.issues?.slice(0,4).map(({reason,path,goal})=>({reason,path,goal}))}))));process.exitCode=result.results.every(r=>r.ok)?0:1}else{const r=await worker.verify(task,proof,{receiptMode:'auto',retainArtifacts:true});if(!r.ok){console.log(r.trial?.issues?.slice(0,2));process.exitCode=1}else{saveResult(r,'.work/lucas-lehmer-necessity152/power-relations');console.log('checked',r.evidence.sha256.task)}}}finally{await worker.close()}
