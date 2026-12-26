// Quadratic freshman dream through explicit two beta-coded weighted binomial sums.
import '../../tools/proofs.mjs';import {entries,vars,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,ex,exists,lemma,use,apply,pack,both,left,right,intro,intros,gen,gens,mp,obtain,obtainAll,unpack,via,sym,congr,invoke,induct,spec,have,cases,witness,witnesses,absurd,replace,request} from '../../tools/calculus.mjs';import {refl,zero,weaken,fromEq,strict,change,posSucc,ne,conflict,plus,posMul,posPred} from '../../tools/order.mjs';import {power as P,choose as C,modEq as M,sub as Sub} from '../../tools/graphs.mjs';import {readChoose,stepChoose} from '../../tools/pascal.mjs';import {sameChoose,firstChoose,outside} from '../../tools/choose.mjs';import {sum,summation,peel,uniqueSum} from '../../tools/sums.mjs';import {divides as dvd,prime as Pr} from '../../tools/sequence.mjs';import {pos} from '../../tools/divisibility.mjs';import {mulDivides} from '../../tools/scaling.mjs';import {nonzero,bound as primeBound} from '../../tools/prime.mjs';import {msym,mtrans,changeM} from '../../tools/modular.mjs';import {prover,saveResult} from '../../tools/prover.mjs';import {Trace,Step,Pair,Bound,gBase,hBase,uniqGoal} from './pair-common.mjs';
const [q,n,k,x,y,z,u,w,a,b,c,d,e,f,g,h,r,t,rx,ry,sx,sy,tx,ty,C1,C2,C3,X1,Y1,X2,Y2,X3,Y3,I,J,K,A,B,D,E,F,G,H,L,R,T,vr,j]=vars('q n k x y z u w a b c d e f g h r t rx ry sx sy tx ty C1 C2 C3 X1 Y1 X2 Y2 X3 Y3 I J K A B D E F G H L R T vr j');
const tr=(q,g,h,n,x,y)=>replace(Trace(q,n,x,y),new Map([[gBase,g],[hBase,h]]));
const readTr=(q,g,h,n,x,y,body)=>obtainAll([x,y],tr(q,g,h,n,x,y),spec(I,exists([J,K],tr(q,g,h,I,J,K)),n,apply('llg_trace_total',[q,g,h],[posSucc(q[1])])),body);
const sameTr=(q,g,h,n,x,y,a,b,l='hyp',r='hyp')=>invoke([A,B,D,E],[tr(q,g,h,n,A,B),tr(q,g,h,n,D,E)],and(eq(A,D),eq(B,E)),[x,y,a,b],[l,r],spec(I,every([A,B,D,E],impl(tr(q,g,h,I,A,B),tr(q,g,h,I,D,E),and(eq(A,D),eq(B,E)))),n,use('llg_trace_unique',q,g,h)));
const step=(q,g,h,n,x,y,a,b)=>right(Bound(q,a,b),apply('llg_trace_at_succ',[q,g,h,n,x,y,a,b]));
const mr=(q,x)=>use('nat_mod_eq_refl',q,x),ma=(q,x,y,u,w,h,k)=>apply('nat_mod_eq_add',[q,x,y,u,w],[h,k]),mm=(q,x,y,u,w,h,k)=>apply('nat_mod_eq_mul',[q,x,y,u,w],[h,k]),ms=(q,x,y,h)=>msym(q,x,y,h),mc=(q,x,y,z,h,k)=>mtrans(q,x,y,z,h,k),scale=(q,x,y,f,h)=>mm(q,f,f,x,y,mr(q,f),h);
const fields=(q,n,k,x,c,a,b,im)=>[C(n,k,c),tr(s(q),0,1,k,a,b),eq(x,mul(c,im?b:a))];
const term=(q,n,im)=>(k,x)=>{const [c,a,b]=vars('coefficient real imaginary');return exists([c,a,b],conj(...fields(q,n,k,x,c,a,b,im)))};
const open=(q,n,k,x,c,a,b,im,body,p='hyp')=>obtainAll([c,a,b],conj(...fields(q,n,k,x,c,a,b,im)),p,unpack(fields(q,n,k,x,c,a,b,im),'hyp',body));
const Term=(q,n,k,x,im)=>term(q,n,im)(k,x);
const total=(q,n,k,im)=>readChoose(n,k,c,readTr(s(q),0,1,k,a,b,witnesses([mul(c,im?b:a),c,a,b],pack('hyp','hyp','rfl'))));
const unique=(q,n,k,x,y,im)=>open(q,n,k,x,C1,X1,Y1,im,open(q,n,k,y,C2,X2,Y2,im,via(mul(C1,im?Y1:X1),'hyp',mul(C2,im?Y1:X1),congr(t,mul(t,im?Y1:X1),C1,C2,sameChoose(n,k,C1,C2)),mul(C2,im?Y2:X2),congr(t,mul(C2,t),im?Y1:X1,im?Y2:X2,im?right(eq(X1,X2),sameTr(s(q),0,1,k,X1,Y1,X2,Y2)):left(eq(Y1,Y2),sameTr(s(q),0,1,k,X1,Y1,X2,Y2))),sym())));
const key=im=>im?'scope_ll_odd_sum':'scope_ll_even_sum';const S=(q,n,L,x,im)=>sum(term(q,n,im),L,x);const readS=(q,n,L,x,im,body)=>obtain(x,S(q,n,L,x,im),spec(I,ex(J,S(q,n,I,J,im)),L,use(key(im)+'_total',q,n)),body);const peelS=(q,n,L,x,u,w,im,body,p='hyp')=>peel(key(im),[q,n],term(q,n,im),L,x,u,w,body,p);const sameS=(q,n,L,x,y,im,p='hyp',r='hyp')=>uniqueSum(key(im),[q,n],term(q,n,im),L,x,y,p,r);
// The generic fold declaration has totality with no assumptions; q=0 also has a formal step totality problem. Use a positive modulus parameter q+1, so term existence is unconditional.

for(const im of [false,true])summation(key(im),[q,n],term(q,n,im),i=>total(q,n,i,im),(i,x,y)=>unique(q,n,i,x,y,im));
const tr0=(q,x,y)=>apply('llg_trace_zero',[s(q),0,1,x,y]);
for(const im of [false,true]){
 const name=key(im);const val=im?0:1;
 lemma(name+'_term_zero',[q,n,x],[Term(q,n,0,x,im)],eq(x,val),open(q,n,0,x,c,a,b,im,via(mul(c,im?b:a),'hyp',mul(1,im?b:a),congr(t,mul(t,im?b:a),c,1,firstChoose(n,c)),mul(1,val),congr(t,mul(1,t),im?b:a,val,im?right(eq(a,1),tr0(q,a,b)):left(eq(b,0),tr0(q,a,b))),'ring')));
 lemma(name+'_term_outside',[q,n,k,x],[lt(n,k),Term(q,n,k,x,im)],eq(x,0),open(q,n,k,x,c,a,b,im,via(mul(c,im?b:a),'hyp',mul(0,im?b:a),congr(t,mul(t,im?b:a),c,0,outside(n,k,c)),'ring')));
 lemma(name+'_one',[q,n,x],[S(q,n,1,x,im)],eq(x,val),peelS(q,n,0,x,u,w,im,via(add(u,w),'hyp',add(0,w),congr(t,add(t,w),u,0,apply(name+'_zero',[q,n,u])),add(0,val),congr(t,add(0,t),w,val,apply(name+'_term_zero',[q,n,w])),'ring')));
 const coeff=stepChoose(n,k,C1,C3,C2);
 const same=im?right(eq(X1,X2),sameTr(s(q),0,1,s(k),X1,Y1,X2,Y2)):left(eq(Y1,Y2),sameTr(s(q),0,1,s(k),X1,Y1,X2,Y2));
 const rho=im?Y1:X1,rho2=im?Y2:X2,prev=im?X3:Y3,mult=im?1:3;
 const pStep=step(s(q),0,1,k,X3,Y3,X1,Y1);const raw=im?right(M(s(q),add(mul(0,X3),mul(mul(3,1),Y3)),X1),pStep):left(M(s(q),add(mul(1,X3),mul(0,Y3)),Y1),pStep);
 const relation=changeM(s(q),rho,mul(mult,prev),rho,im?add(mul(1,X3),mul(0,Y3)):add(mul(0,X3),mul(mul(3,1),Y3)),ms(s(q),im?add(mul(1,X3),mul(0,Y3)):add(mul(0,X3),mul(mul(3,1),Y3)),rho,raw),'rfl','ring');
 const leftEq=via(mul(C1,rho),'hyp',mul(add(C3,C2),rho),congr(t,mul(t,rho),C1,add(C3,C2),coeff),add(mul(C2,rho),mul(C3,rho)),'ring',add(mul(C2,rho2),mul(C3,rho)),congr(t,add(mul(C2,t),mul(C3,rho)),rho,rho2,same),congr(t,add(t,mul(C3,rho)),mul(C2,rho2),y,sym()));
 const rawM=ma(s(q),y,y,mul(C3,rho),mul(C3,mul(mult,prev)),mr(s(q),y),scale(s(q),rho,mul(mult,prev),C3,relation));
 const stepTerm=changeM(s(q),x,add(y,mul(mult,z)),add(y,mul(C3,rho)),add(y,mul(C3,mul(mult,prev))),rawM,sym(leftEq),via(add(y,mul(mult,mul(C3,prev))),'ring',congr(t,add(y,mul(mult,t)),mul(C3,prev),z,sym())));
 lemma(name+'_term_pascal',[q,n,k,x,y,z],[Term(q,s(n),s(k),x,im),Term(q,n,s(k),y,im),Term(q,n,k,z,!im)],M(s(q),x,add(y,mul(mult,z))),open(q,s(n),s(k),x,C1,X1,Y1,im,open(q,n,s(k),y,C2,X2,Y2,im,open(q,n,k,z,C3,X3,Y3,!im,stepTerm))));
}

for(const im of [false,true]){
 const name=key(im),mult=im?1:3,val=im?0:1;
 const prop=k=>every([rx,ry,sx],impl(S(q,s(n),s(k),rx,im),S(q,n,s(k),ry,im),S(q,n,k,sx,!im),M(s(q),rx,add(ry,mul(mult,sx)))));
 const base=gens([x,y,z],intros(3,changeM(s(q),x,add(y,mul(mult,z)),val,val,mr(s(q),val),sym(apply(name+'_one',[q,s(n),x])),via(add(val,mul(mult,0)),'ring',add(y,mul(mult,0)),congr(t,add(t,mul(mult,0)),val,y,sym(apply(name+'_one',[q,n,y]))),congr(t,add(y,mul(mult,t)),0,z,sym(apply(key(!im)+'_zero',[q,n,z])))))));
 const old=invoke([rx,ry,sx],[S(q,s(n),s(k),rx,im),S(q,n,s(k),ry,im),S(q,n,k,sx,!im)],M(s(q),rx,add(ry,mul(mult,sx))),[u,a,r]);
 const modStep=ma(s(q),u,add(a,mul(mult,r)),w,add(b,mul(mult,t)),old,apply(name+'_term_pascal',[q,n,k,w,b,t]));
 const rhs=via(add(add(a,mul(mult,r)),add(b,mul(mult,t))),'ring',add(add(a,b),mul(mult,add(r,t))),'ring',add(y,mul(mult,add(r,t))),congr(vr,add(vr,mul(mult,add(r,t))),add(a,b),y,sym()),congr(vr,add(y,mul(mult,vr)),add(r,t),z,sym()));
 const result=changeM(s(q),x,add(y,mul(mult,z)),add(u,w),add(add(a,mul(mult,r)),add(b,mul(mult,t))),modStep,sym(),rhs);
 const advance=gens([x,y,z],intros(3,peelS(q,s(n),s(k),x,u,w,im,peelS(q,n,s(k),y,a,b,im,peelS(q,n,k,z,r,t,!im,result)))));
 lemma(name+'_prefix_pascal',[q,n],[],all(k,prop(k)),induct(k,base,advance));
}
// The trace at (1,1)^n is the pair of full binomial sums modulo q+1.
const fullProp=n=>every([x,y,u,w],impl(S(q,n,s(n),x,false),S(q,n,s(n),y,true),tr(s(q),1,1,n,u,w),and(M(s(q),x,u),M(s(q),y,w))));
const fixed0=apply('llg_trace_zero',[s(q),1,1,u,w]);
const start=gens([x,y,u,w],intros(3,both(changeM(s(q),x,u,1,1,mr(s(q),1),sym(apply(key(false)+'_one',[q,0,x])),sym(left(eq(w,0),fixed0))),changeM(s(q),y,w,0,0,mr(s(q),0),sym(apply(key(true)+'_one',[q,0,y])),sym(right(eq(u,1),fixed0))))));
const prev=invoke([rx,ry,sx,sy],[S(q,n,s(n),rx,false),S(q,n,s(n),ry,true),tr(s(q),1,1,n,sx,sy)],and(M(s(q),rx,sx),M(s(q),ry,sy)),[a,b,c,d]);
const nextStep=step(s(q),1,1,n,c,d,u,w);
function project(im){let name=key(im),mult=im?1:3,X=im?y:x,U=im?w:u,base=im?b:a,other=im?a:b,old=im?h:g,coord=im?d:c,otherCoord=im?c:d;
 const before=invoke([rx,ry,sx],[S(q,s(n),s(s(n)),rx,im),S(q,n,s(s(n)),ry,im),S(q,n,s(n),sx,!im)],M(s(q),rx,add(ry,mul(mult,sx))),[X,old,other],['hyp','hyp','hyp'],spec(I,every([rx,ry,sx],impl(S(q,s(n),s(I),rx,im),S(q,n,s(I),ry,im),S(q,n,I,sx,!im),M(s(q),rx,add(ry,mul(mult,sx))))),s(n),use(name+'_prefix_pascal',q,n)));
 const rawEq=via(add(r,t),'hyp',add(base,t),congr(j,add(j,t),r,base,sameS(q,n,s(n),r,base,im)),add(base,0),congr(j,add(base,j),t,0,apply(name+'_term_outside',[q,n,s(n),t],[refl(s(n)),'hyp'])),'ring');
 const first=changeM(s(q),X,add(base,mul(mult,other)),X,add(old,mul(mult,other)),before,'rfl',congr(j,add(j,mul(mult,other)),old,base,rawEq));
 const second=ma(s(q),base,coord,mul(mult,other),mul(mult,otherCoord),im?right(M(s(q),a,c),prev):left(M(s(q),b,d),prev),scale(s(q),other,otherCoord,mult,im?left(M(s(q),b,d),prev):right(M(s(q),a,c),prev)));
 const raw=im?add(mul(1,c),mul(1,d)):add(mul(1,c),mul(mul(3,1),d));const last=changeM(s(q),add(coord,mul(mult,otherCoord)),U,raw,U,im?right(M(s(q),add(mul(1,c),mul(mul(3,1),d)),u),nextStep):left(M(s(q),add(mul(1,c),mul(1,d)),w),nextStep),'ring','rfl');
 const consequence=mc(s(q),X,add(base,mul(mult,other)),U,first,mc(s(q),add(base,mul(mult,other)),add(coord,mul(mult,otherCoord)),U,second,last));
 return peelS(q,n,s(n),old,r,t,im,consequence);
}
const advance=gens([x,y,u,w],intros(3,readS(q,n,s(n),a,false,readS(q,n,s(n),b,true,readS(q,n,s(s(n)),g,false,readS(q,n,s(s(n)),h,true,readTr(s(q),1,1,n,c,d,both(project(false),project(true)))))))));
lemma('scope_ll_binomial_pair_power',[q],[],all(n,fullProp(n)),induct(n,start,advance));






const Fm=id=>{const rr=entries.get(id);return every(rr.xs,impl(...rr.hs,rr.goal))};const names=['scope_ll_binomial_pair_power'];lemma('scope_ll_frobenius_prefix_trial',[],[],conj(...names.map(Fm)),pack(...names.map(id=>use(id))));const proof=request('scope_ll_frobenius_prefix_trial'),task=['pa',proof[1],'?'];console.log('candidate bytes',JSON.stringify(proof).length);const worker=prover([]);try{const r=await worker.verify(task,proof,{receiptMode:'auto',retainArtifacts:true});if(!r.ok){console.log(r.trial?.issues?.slice(0,2));process.exitCode=1}else{saveResult(r,'.work/lucas-lehmer-necessity152/binomial-pair');console.log('checked',r.evidence.sha256.task)}}finally{await worker.close()}
