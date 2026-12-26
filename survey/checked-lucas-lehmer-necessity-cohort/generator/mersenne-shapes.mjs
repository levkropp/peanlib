import '../../tools/proofs.mjs';import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,ex,exists,gen,gens,intro,intros,mp,ap,pack,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr,request,entries,gap} from '../../tools/calculus.mjs';import {refl,zero,weaken,fromEq,strict,change,posSucc,ne,conflict,plus,posMul,posPred,times,convert,trans,leLt,eqLE,unsucc} from '../../tools/order.mjs';import {power as P,modEq as M,quotient as Q,remainder as R,sub as Sub,odd as Odd} from '../../tools/graphs.mjs';import {prime as Pr,divides as dvd,either} from '../../tools/sequence.mjs';import {readPower,samePower} from '../../tools/recursion.mjs';import {zeroPower,stepPower,nextPower,powerValue,setPower,peelPower} from '../../tools/power.mjs';import {forward,reverse,iff,dvdLE,factor,addRightCan} from '../../tools/divisibility.mjs';import {readR,remBound,sameRemainder} from '../../tools/mod-order.mjs';import {openR} from '../../tools/division.mjs';import {nonzero} from '../../tools/prime.mjs';import {prover,saveResult} from '../../tools/prover.mjs';
const [q,k,e,l,n,N,t,r,j,x,y,u,w,i,a,b,A,B,C,D]=vars('prime exponent power half pred full t r j x y u w i a b A B C D');
const noThreeTwo=intro(conflict(2,3,refl(3),dvdLE(3,2,'hyp',nonzero(2,posSucc(1)))));
const prop=k=>all(x,imp(P(2,k,x),neg(dvd(3,x))));
const base=gen(x,intro(intro(mp(dvd(3,1),apply('nat_prime_not_dvd_one',[3],[use('nat_prime_three')]),change(t=>dvd(3,t),x,1,zeroPower(2,x),'hyp')))));
const prior=invoke([A],[P(2,k,A)],neg(dvd(3,A)),[u]);
const advance=gen(x,intro(peelPower(2,k,x,u,change(t=>neg(dvd(3,t)),mul(u,2),x,sym(),apply('nat_prime_not_dvd_mul',[3,u,2],[use('nat_prime_three'),prior,noThreeTwo])))));
lemma('scope_ll_pow_two_no_three',[],[],all(k,prop(k)),induct(k,base,advance));
const eqQ=eq(q,add(mul(8,t),7)),eqL=eq(l,add(mul(4,t),3));
const qPlus=via(mul(4,e),'hyp',mul(4,mul(2,s(t))),congr(i,mul(4,i),e,mul(2,s(t)),'hyp'),'ring');
const lPlus=via(mul(2,e),'hyp',mul(2,mul(2,s(t))),congr(i,mul(2,i),e,mul(2,s(t)),'hyp'),'ring');
const qEq=addRightCan(q,add(mul(8,t),7),1,qPlus);const lEq=addRightCan(l,add(mul(4,t),3),1,lPlus);
const gt3=change(i=>lt(3,i),add(mul(8,t),7),q,sym(qEq),convert(4,add(mul(8,t),7),add(0,4),add(mul(8,t),7),plus(0,mul(8,t),4,7,zero(mul(8,t)),witness(3,'ring'))));
const qR8=apply('division_remainder',[q,8,t,7],[both(refl(8),sym(qEq))]);
const qDiv=apply('division_quotient',[q,2,l,1],[both(refl(2),via(add(mul(2,add(mul(4,t),3)),1),congr(i,add(mul(2,i),1),l,add(mul(4,t),3),lEq),add(mul(8,t),7),'ring',sym(qEq)))]);
const lOdd=witness(add(mul(2,t),1),via(add(mul(4,t),3),lEq,'ring'));
lemma('scope_ll_mersenne_shape_explicit',[q,e,l,t],[eq(add(q,1),mul(4,e)),eq(add(l,1),mul(2,e)),eq(e,mul(2,s(t)))],conj(lt(3,q),Q(q,2,l),Odd(l),R(q,8,7)),pack(gt3,qDiv,lOdd,qR8));
const epPos=apply('power_mono_exponent',[2,0,j,1,r],[posSucc(1),zero(j),use('power_start',2),'hyp']);
const rPos=strict(0,r,zero(r),intro(conflict(0,1,refl(1),change(i=>le(1,i),r,0,sym(),epPos))));
const shape=obtain(j,eq(k,s(j)),posPred(k,'hyp'),peelPower(2,j,e,r,obtain(t,eq(r,s(t)),posPred(r,rPos),apply('scope_ll_mersenne_shape_explicit',[q,e,l,t],['hyp','hyp',via(mul(r,2),'hyp',mul(s(t),2),congr(i,mul(i,2),r,s(t),'hyp'),'ring')])) ,change(i=>P(2,i,e),k,s(j),'hyp','hyp')));
lemma('scope_ll_mersenne_shape',[q,k,e,l],[lt(0,k),P(2,k,e),eq(add(q,1),mul(4,e)),eq(add(l,1),mul(2,e))],conj(lt(3,q),Q(q,2,l),Odd(l),R(q,8,7)),shape);
const qNo3=intro(conflict(3,q,'hyp',fromEq(q,3,sym(forward(dvd(3,q),eq(3,q),apply('nat_prime_dvd_prime_iff_eq',[3,q],[use('nat_prime_three'),'hyp']))))));
const nNo3=invoke([A],[P(2,s(s(k)),A)],neg(dvd(3,A)),[N],['hyp'],spec(i,prop(i),s(s(k)),use('scope_ll_pow_two_no_three')));
const bound=unsucc(r,2,remBound(q,3,r,posSucc(2)));
const r0=eq(r,0),r1=eq(r,1),r2=eq(r,2);
const notZero=intro(mp(dvd(3,q),qNo3,forward(eq(r,0),dvd(3,q),apply('remainder_eq_zero_iff_dvd',[q,3,r]))));
const notTwo=intro(openR(q,3,r,t,mp(dvd(3,N),nNo3,witness(s(t),via(add(add(mul(3,t),r),1),'ring',add(q,1),congr(i,add(i,1),add(mul(3,t),r),q,'hyp'),'hyp'))),posSucc(2),'hyp'));
// In the notTwo construction replace r=2 explicitly before ring normalization.
const notTwoFixed=intro(openR(q,3,r,t,mp(dvd(3,N),nNo3,witness(s(t),via(add(add(mul(3,t),2),1),'ring',add(add(mul(3,t),r),1),congr(i,add(add(mul(3,t),i),1),2,r,sym()),add(q,1),congr(i,add(i,1),add(mul(3,t),r),q,'hyp'),'hyp'))),posSucc(2),'hyp'));
const posR=strict(0,r,zero(r),intro(mp(eq(r,0),notZero,sym())));
const oneLe=posR;
const ge2=strict(1,r,oneLe,intro(mp(eq(r,1),'hyp',sym())));
const oneEq=cases(eq(r,1),eq(r,1),'hyp',absurd(mp(eq(r,2),notTwoFixed,eqLE(r,2,bound,ge2))));
lemma('scope_ll_mersenne_mod_three',[q,k,N],[Pr(q),lt(3,q),P(2,s(s(k)),N),eq(add(q,1),N)],R(q,3,1),readR(q,3,r,change(i=>R(q,3,i),r,1,oneEq,'hyp')));
const Fm=id=>{let rr=entries.get(id);return every(rr.xs,impl(...rr.hs,rr.goal))};const names=['scope_ll_mersenne_shape','scope_ll_mersenne_mod_three'];lemma('scope_ll_mersenne_shapes',[],[],conj(...names.map(Fm)),pack(...names.map(id=>use(id))));const proof=request('scope_ll_mersenne_shapes'),task=['pa',proof[1],'?'];console.log('candidate bytes',JSON.stringify(proof).length);const worker=prover([]);try{if(process.env.TRIAL){const result=await worker.trials(task,[proof[2]]);console.log(JSON.stringify(result.results.map(r=>({ok:r.ok,issues:r.issues?.slice(0,5).map(({reason,path,goal})=>({reason,path,goal}))}))));process.exitCode=result.results.every(r=>r.ok)?0:1}else{const r=await worker.verify(task,proof,{receiptMode:'auto',retainArtifacts:true});if(!r.ok){console.log(r.trial?.issues?.slice(0,2));process.exitCode=1}else{saveResult(r,'.work/lucas-lehmer-necessity152/mersenne-shapes');console.log('checked',r.evidence.sha256.task)}}}finally{await worker.close()}


