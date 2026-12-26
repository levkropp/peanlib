import '../../tools/proofs.mjs';import fs from 'node:fs';import assert from 'node:assert/strict';import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,ex,exists,gen,gens,intro,intros,mp,ap,pack,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr,request,entries,replace,lower} from '../../tools/calculus.mjs';import {refl,zero,weaken,fromEq,strict,change,leLt,posSucc,ne,conflict,plus,posMul,posPred} from '../../tools/order.mjs';import {power as P,modEq as M,quotient as Q,remainder as R,sub as Sub,even as Ev,odd as Odd} from '../../tools/graphs.mjs';import {prime as Pr,divides as dvd,either} from '../../tools/sequence.mjs';import {forward,reverse,iff,dvdLE} from '../../tools/divisibility.mjs';import {nonzero} from '../../tools/prime.mjs';import {evenDvd} from '../../tools/even.mjs';import {sameRemainder} from '../../tools/mod-order.mjs';import {msym,mtrans,changeM} from '../../tools/modular.mjs';import {prover,saveResult} from '../../tools/prover.mjs';
function lift(f,ctx=[]){if(!Array.isArray(f))return f;const [op,...a]=f;if(op==='v')return ctx[a[0]];if(op==='all'||op==='ex'){const x=v('bound_'+ctx.length);return (op==='all'?all:ex)(x,lift(a[0],[x,...ctx]))}return [op,...a.map(x=>lift(x,ctx))]}
const raw=p=>JSON.parse(fs.readFileSync(p,'utf8'));const qrRaw=raw('survey/quadratic-reciprocity-landmark/evidence/full-target.json'),twoRaw=raw('survey/quadratic-reciprocity-two-exact/evidence/full-target.json'),eulerRaw=raw('survey/checked-quadratic-criterion-cohort/evidence/original-full-target.json');const QR=lift(qrRaw),Two=lift(twoRaw),Euler=lift(eulerRaw);const Beta=lift(eulerRaw[1]),Crit=lift(eulerRaw[2][1]),Dich=lift(eulerRaw[2][2]);const euCrit=left(Dich,right(Beta)),euDich=right(Crit,right(Beta));
const [q,l,n,x,y,a,b,c,d,u,w,L,H,I,J,K,A,B,C,D,E,F,i]=vars('prime half predecessor twoPower threePower a b c d u w quotientLeft quotientRight I J K A B C D E F i');
const Sq=(q,a)=>{const Z=v('square root');return ex(Z,M(q,mul(Z,Z),a))};const Or=(q)=>either(R(q,8,1),R(q,8,7));const noEq=(a,b,h)=>intro(mp(eq(b,a),h,sym()));
const gt2=weaken(2,q,weaken(3,q,'hyp')); // q>3 allows 2<q through explicit gap below.
const qn2=intro(conflict(3,q,'hyp',change(i=>le(i,3),2,q,sym(),use('le_succ',2))));
const qn3=intro(conflict(3,q,'hyp',change(i=>le(i,3),3,q,sym(),refl(3))));
const noDvd=a=>intro(conflict(a,q,a===2?leLt(2,3,q,use('le_succ',2),'hyp'):'hyp',dvdLE(q,a,'hyp',nonzero(a,posSucc(a-1)))));
const noMod=a=>intro(mp(dvd(q,a),noDvd(a),apply('mod_eq_zero_dvd',[q,a])));
const twoIff=invoke([A],[Pr(A),neg(eq(A,2))],iff(Sq(A,2),Or(A)),[q],['hyp',qn2]);
const squareTwo=reverse(Sq(q,2),Or(q),twoIff,intro('hyp'));
const crit=z=>invoke([A,B,C,D],[Pr(B),neg(M(B,A,0)),Q(B,2,C),P(A,C,D)],iff(Sq(B,A),M(B,D,1)),[z,q,l,z===2?x:y],['hyp',noMod(z),'hyp','hyp'],euCrit);
const twoPower=forward(Sq(q,2),M(q,x,1),crit(2),squareTwo);
const qrGoal=(q,a)=>exists([L,H],conj(Q(q,2,L),Q(a,2,H),iff(Ev(mul(L,H)),iff(Sq(q,a),Sq(a,q)))));
const qr=invoke([A,B],[Pr(A),Pr(B),neg(eq(A,2)),neg(eq(B,2)),neg(eq(A,B))],qrGoal(A,B),[q,3],['hyp',use('nat_prime_three'),qn2,intro(mp(eq(2,3),ne(2,3,refl(3)),sym())),qn3]);
const sq3=witness(1,changeM(3,mul(1,1),q,1,q,sameRemainder(q,3,1),'ring','rfl'));
const q1=apply('division_quotient',[3,2,1,1],[both(refl(2),'ring')]);
const lEq=apply('quotient_unique',[q,2,L,l]),hEq=apply('quotient_unique',[3,2,H,1],['hyp',q1]);
const evenFrom=reverse(Ev(mul(L,H)),iff(Sq(q,3),Sq(3,q)),'hyp',both(intro(sq3),intro('hyp')));
const evenL=change(i=>Ev(i),mul(L,H),l,via(mul(l,H),congr(i,mul(i,H),L,l,lEq),mul(l,1),congr(i,mul(l,i),H,1,hEq),'ring'),evenFrom);
const noSquareThree= intro(obtainAll([L,H],conj(Q(q,2,L),Q(3,2,H),iff(Ev(mul(L,H)),iff(Sq(q,3),Sq(3,q)))),qr,unpack([Q(q,2,L),Q(3,2,H),iff(Ev(mul(L,H)),iff(Sq(q,3),Sq(3,q)))],'hyp',mp(dvd(2,l),apply('odd_not_two_dvd_nat',[l]),evenDvd(l,evenL)))));
const noOne=intro(mp(Sq(q,3),noSquareThree,reverse(Sq(q,3),M(q,y,1),crit(3),'hyp')));
const dich=invoke([A,B,C,D,E],[Pr(B),neg(M(B,A,0)),Sub(B,1,C),Q(B,2,D),P(A,D,E)],either(M(B,E,C),M(B,E,1)),[3,q,n,l,y],['hyp',noMod(3),'hyp','hyp','hyp'],euDich);
const threePower=cases(M(q,y,n),M(q,y,n),'hyp',absurd(mp(M(q,y,1),noOne,mp(neg(M(q,y,n)),dich))));
const cond=[Pr(q),lt(3,q),Q(q,2,l),Odd(l),R(q,8,7),R(q,3,1),Sub(q,1,n),P(2,l,x),P(3,l,y)];
lemma('scope_ll_euler_two_three',[],[QR,Two,Euler],every([q,l,n,x,y],impl(...cond,and(M(q,x,1),M(q,y,n)))),gens([q,l,n,x,y],intros(cond.length,both(twoPower,threePower))));
const proof=request('scope_ll_euler_two_three'),task=['pa',proof[1],'?']; console.log('candidate bytes',JSON.stringify(proof).length);assert.deepEqual(task[1][1],qrRaw);assert.deepEqual(task[1][2][1],twoRaw);assert.deepEqual(task[1][2][2][1],eulerRaw);const worker=prover([]);try{if(process.env.TRIAL){let t=await worker.trials(task,[proof[2]]);console.log(JSON.stringify(t.results.map(r=>({ok:r.ok,issues:r.issues?.slice(0,4).map(({reason,path,goal})=>({reason,path,goal}))}))));process.exitCode=t.results.every(r=>r.ok)?0:1}else{const r=await worker.verify(task,proof,{receiptMode:'auto',retainArtifacts:true});if(!r.ok){console.log(r.trial?.issues?.slice(0,2));process.exitCode=1}else{saveResult(r,'.work/lucas-lehmer-necessity152/euler-two-three');console.log('checked',r.evidence.sha256.task)}}}finally{await worker.close()}


