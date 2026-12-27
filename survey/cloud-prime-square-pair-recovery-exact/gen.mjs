import '../../tools/proofs.mjs'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,ap,pack,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr,request,entries} from '../../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,prev,succLe,opposite,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelLt,cancelMulLt,posSucc,posPred,posMul} from '../../tools/order.mjs'
import {division as D,modEq as M,odd as O,quotient as Q} from '../../tools/graphs.mjs'
import {prime as Pr,divides as dvd} from '../../tools/sequence.mjs'
import {iff,forward,reverse,pos,dvdLE,factor} from '../../tools/divisibility.mjs'
import {bound,nonzero} from '../../tools/prime.mjs'
import {mtrans,msym,changeM} from '../../tools/modular.mjs'
import {tabulate,tabulated,valid,readValid} from '../../tools/tabulate.mjs'
import {mapsInto,injective} from '../../tools/finite.mjs'
import {prover,saveResult,installReplayArtifacts} from '../../tools/prover.mjs'
const [p,h,a,b,c,d,t,u,w,i,j,z,r,k,m,A,B,X,q]=vars('p h a b c d gap u w i j residue r k m code stride target halfq')
const sq=x=>mul(x,x),sum=(...xs)=>xs.reduce((a,b)=>add(a,b)),norm=(...xs)=>sum(...xs.map(sq)),twice=x=>mul(2,x)
const H=s(h),N=mul(2,H),pEq=eq(p,add(twice(h),1))
const sumAB=add(a,b),gEq=eq(add(a,t),b),MAB=M(p,sq(a),sq(b))
const sqGap=via(sq(add(a,t)),rw(b,add(a,t),sym()),add(sq(a),mul(t,add(a,add(a,t)))),'ring',rw(add(a,t),b,'hyp'))
const gapM=changeM(p,add(sq(a),0),add(sq(a),mul(t,sumAB)),sq(a),sq(b),'hyp','ring',sqGap)
const dProduct=apply('mod_eq_zero_dvd',[p,mul(t,sumAB)],[msym(p,0,mul(t,sumAB),apply('nat_mod_eq_add_left_cancel_prime',[p,0,mul(t,sumAB),sq(a)],[gapM]))])
const tNZ=intro(mp(eq(a,b),'hyp',via(add(a,t),rw(t,0,'hyp'),'hyp')))
const sumLt=change(v=>lt(sumAB,v),add(H,h),p,via(add(twice(h),1),'ring',sym()),plusLt(a,H,b,h,'hyp',unsucc(b,h))) 
const tLe=fromEq(add(a,t),b,'hyp')
const tSmall=trans(t,add(a,t),sumAB,witness(a,'ring'),change(v=>le(v,sumAB),b,add(a,t),sym(),witness(a,'ring')))
const tLt=leLt(t,sumAB,p,tSmall,sumLt)
const sumNZ=intro(mp(eq(t,0),tNZ,eqLE(t,0,trans(t,sumAB,0,tSmall,fromEq(sumAB,0,'hyp')),zero(t))))
const notDvdT=intro(conflict(t,p,tLt,dvdLE(p,t,'hyp',tNZ)))
const notDvdSum=intro(conflict(sumAB,p,sumLt,dvdLE(p,sumAB,'hyp',sumNZ)))
lemma('f4_initial_square_gap',[p,h,a,b,t],[Pr(p),pEq,lt(a,H),lt(b,H),gEq,MAB],eq(a,b),
cases(eq(a,b),eq(a,b),'hyp',absurd(mp(dvd(p,mul(t,sumAB)),apply('nat_prime_not_dvd_mul',[p,t,sumAB],['hyp',notDvdT,notDvdSum]),dProduct))))
lemma('f4_initial_square_inj',[p,h,a,b],[Pr(p),pEq,lt(a,H),lt(b,H),MAB],eq(a,b),
cases(eq(a,b),le(a,b),gap(t,a,b,apply('f4_initial_square_gap',[p,h,a,b,t])),
gap(t,b,a,sym(apply('f4_initial_square_gap',[p,h,b,a,t],['hyp','hyp','hyp','hyp','hyp',msym(p,sq(a),sq(b))])),opposite(a,b))))
const negR=(p,b,z)=>M(p,add(z,sq(b)),X);
const getRem=(m,a,q,r)=>change(v=>M(m,v,r),add(mul(m,q),r),a,right(lt(r,m)),use('nat_mod_eq_modulus_mul_add',m,q,r));
const compGoal=exists([z],and(lt(z,p),negR(p,b,z))),cNorm=add(X,mul(twice(h),sq(b)));
const targetMod=changeM(p,add(cNorm,sq(b)),X,add(mul(p,sq(b)),X),X,use('nat_mod_eq_modulus_mul_add',p,sq(b),X),via(add(mul(add(twice(h),1),sq(b)),X),rw(p,add(twice(h),1),'hyp'),'ring'));
lemma('f4_initial_complement',[p,h,X,b],[lt(0,p),pEq],compGoal,
 obtainAll([u,r],D(cNorm,p,u,r),apply('division_total',[cNorm,p]),
 witness(r,both(left(eq(add(mul(p,u),r),cNorm)),mtrans(p,add(r,sq(b)),add(cNorm,sq(b)),X,apply('nat_mod_eq_add_right',[p,r,cNorm,sq(b)],[msym(p,cNorm,r,getRem(p,cNorm,u,r))]),targetMod)))));
// Remaining table proof below.
const P=(i,z)=>{const b=v('secondIndex');return conj(lt(z,p),imp(lt(i,H),M(p,sq(i),z)),imp(le(H,i),ex(b,and(eq(add(H,b),i),negR(p,b,z)))))}
tabulate('f4_initial_tabulate',[p,h,X],P)
const first=(i)=>obtainAll([k,z],D(sq(i),p,k,z),apply('division_total',[sq(i),p],[leLt(0,1,p,zero(1),bound(p))]),
witness(z,pack(left(eq(add(mul(p,k),z),sq(i))),intro(getRem(p,sq(i),k,z)),intro(absurd(conflict(i,H))))))
const second=(i)=>gap(b,H,i,
obtain(z,and(lt(z,p),negR(p,b,z)),apply('f4_initial_complement',[p,h,X,b],[leLt(0,1,p,zero(1),bound(p)),'hyp']),
unpack([lt(z,p),negR(p,b,z)],'hyp',witness(z,pack('hyp',intro(absurd(conflict(i,H,'hyp',notLt(i,H)))),intro(witness(b,both('hyp','hyp'))))))),notLt(i,H))
const total=gen(i,intro(cases(ex(z,P(i,z)),lt(i,H),first(i),second(i))))
const pParts=(i,z)=>{const b=v('secondIndex');return [lt(z,p),imp(lt(i,H),M(p,sq(i),z)),imp(le(H,i),ex(b,and(eq(add(H,b),i),negR(p,b,z))))]}
const readP=(i,z,body)=>unpack(pParts(i,z),readValid(P,A,B,N,i,z),body)
const firstRead=(i)=>mp(lt(i,H),'hyp')
const secondRead=(i,b,body)=>obtain(b,and(eq(add(H,b),i),negR(p,b,z)),mp(le(H,i),'hyp',notLt(i,H)),unpack([eq(add(H,b),i),negR(p,b,z)],'hyp',body))
const bounds=gens([i,z],intros(2,readP(i,z,'hyp')))
const iBound=(i,b)=>cancelLt(b,H,H,change(v=>lt(v,add(H,H)),i,add(b,H),via(add(H,b),sym(),'ring'),change(v=>lt(i,v),N,add(H,H),'ring','hyp')))
const initGoal=(p,h)=>{const [a,b]=vars('a b');return exists([a,b],conj(le(a,h),le(b,h),M(p,add(sq(a),sq(b)),X)))};
const pBig=lt(2,p);
const cross=(i,b)=>{const normAB=add(sq(i),sq(b));
 const mod=mtrans(p,normAB,add(z,sq(b)),X,apply('nat_mod_eq_add_right',[p,sq(i),z,sq(b)],[firstRead(i)]),'hyp');
 return mp(initGoal(p,h),'hyp',witnesses([i,b],pack(unsucc(i,h),unsucc(b,h),mod)))};
const firstFirst=apply('f4_initial_square_inj',[p,h,i,j],['hyp','hyp','hyp','hyp',mtrans(p,sq(i),z,sq(j),firstRead(i),msym(p,sq(j),z,firstRead(j)))])
const secondSecond=secondRead(i,a,secondRead(j,b,
have(lt(a,H),iBound(i,a),have(lt(b,H),iBound(j,b),
have(eq(a,b),apply('f4_initial_square_inj',[p,h,a,b],['hyp','hyp','hyp','hyp',
apply('nat_mod_eq_add_right_cancel_prime',[p,sq(a),sq(b),z],[
changeM(p,add(sq(a),z),add(sq(b),z),add(z,sq(a)),add(z,sq(b)),
mtrans(p,add(z,sq(a)),X,add(z,sq(b)),'hyp',msym(p,add(z,sq(b)),X)))] )]),
via(add(H,a),sym(),add(H,b),rw(a,b,'hyp'),'hyp'))))))
const firstSecond=secondRead(j,b,have(lt(b,H),iBound(j,b),absurd(cross(i,b))))
const secondFirst=secondRead(i,b,have(lt(b,H),iBound(i,b),absurd(cross(j,b))))
const injGoal=gens([i,j,z],intros(4,readP(i,z,readP(j,z,cases(eq(i,j),lt(i,H),cases(eq(i,j),lt(j,H),firstFirst,firstSecond),cases(eq(i,j),lt(j,H),secondFirst,secondSecond))))))
lemma('f4_initial_odd',[p,h,X],[Pr(p),pBig,pEq],initGoal(p,h),
['dne',intro(obtainAll([A,B],valid(P,A,B,N),tabulated('f4_initial_tabulate',[p,h,X],P,N,total),
conflict(p,N,change(v=>lt(v,N),add(twice(h),1),p,sym(),witness(0,'ring')),
ap(use('finite_injection_size',p,N,A,B),[mapsInto(A,B,N,p),bounds],[injective(A,B,N),injGoal]))))])
// Full arbitrary prime and exact quotient-half, including p=2.  Quotient graph uniquely binds h.
const qOdd=apply('division_quotient',[p,2,h,1],[both(witness(0),sym())]);
const qEven=apply('division_quotient',[p,2,1,0],[both(witness(1),via(2,'ring',sym()))]);
const qSame=(a,b)=>apply('quotient_unique',[p,2,a,b]);
const oddResult=change(hh=>initGoal(p,hh),h,q,qSame(h,q),apply('f4_initial_odd',[p,h,X],['hyp',strict(2,p,bound(p),intro(mp(eq(p,2),'hyp',sym()))),'hyp']));
const p2res=obtainAll([u,r],D(X,p,u,r),apply('division_total',[X,p],[leLt(0,1,p,zero(1),bound(p))]),
 unpack([lt(r,p),eq(add(mul(p,u),r),X)],'hyp',have(lt(r,2),change(v=>lt(r,v),p,2,'hyp','hyp'),cases(initGoal(p,1),eq(r,0),witnesses([0,0],pack(zero(1),zero(1),changeM(p,add(sq(0),sq(0)),X,r,X,msym(p,X,r,getRem(p,X,u,r)),via(0,'hyp','ring'),'ring'))),have(eq(r,1),eqLE(r,1,unsucc(r,1),pos(r)),witnesses([1,0],pack(refl(1),zero(1),changeM(p,add(sq(1),sq(0)),X,r,X,msym(p,X,r,getRem(p,X,u,r)),via(1,'hyp','ring'),'ring'))))))));
lemma('square_pair_prime',[p,q,X],[Pr(p),Q(p,2,q)],initGoal(p,q),cases(initGoal(p,q),eq(p,2),have(Q(p,2,1),qEven,change(hh=>initGoal(p,hh),1,q,qSame(1,q),p2res)),obtain(h,eq(p,add(twice(h),1)),apply('nat_prime_odd_of_ne_two',[p]),have(Q(p,2,h),qOdd,oddResult))));
const proof=request('square_pair_prime'),task=['pa',proof[1],'?'];console.log('bytes',JSON.stringify(proof).length)
if(!process.env.TRIAL&&!process.env.VERIFY)throw Error('Explicit mode required');const worker=prover([]);try{if(process.env.TRIAL){const r=await worker.trials(task,[proof[2]]);console.log(JSON.stringify(r.results.map(x=>({ok:x.ok,error:x.error,issues:x.issues?.slice(0,4)}))));}else{const {readFileSync}=await import('node:fs');let avail;do{avail=Number(readFileSync('/proc/meminfo','utf8').match(/MemAvailable:\s+(\d+)/)[1]);if(avail<7500000)await new Promise(r=>setTimeout(r,15000))}while(avail<7500000);const r=await worker.verify(task,proof,{receiptMode:'auto',retainArtifacts:true});if(!r.ok){console.log(JSON.stringify(r.trial.issues??r.trial));process.exitCode=1}else{const out='.work/square-pair/square_pair_prime';saveResult(r,out);console.log('retained',installReplayArtifacts(r,out));console.log('stock',r.evidence.sha256.task)}}}finally{await worker.close()}
