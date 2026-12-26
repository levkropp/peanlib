import '../tools/proofs.mjs'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,conj,all,every,exists,ex,gen,gens,intro,intros,mp,ap,spec,pack,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,rw,lemma,apply,use,have,invoke,induct,absurd,cases} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,prev,succLe,opposite,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelLt,cancelMulLt} from '../tools/order.mjs'
import {prime as Pr,either} from '../tools/sequence.mjs'
import {sub as Sub,power as P,quotient as Q,modEq as M,remainder as R,even as E,odd as O} from '../tools/graphs.mjs'
import {pos,iff,forward,reverse} from '../tools/divisibility.mjs'
import {subEq} from '../tools/truncated.mjs'
import {msym,mtrans,changeM,sameMod} from '../tools/modular.mjs'
import {readPower,samePower} from '../tools/recursion.mjs'
import {sumPower,zeroPower,setPower} from '../tools/power.mjs'
import {bound} from '../tools/prime.mjs'
import {remBound} from '../tools/mod-order.mjs'
import {prover,saveResult,installReplayArtifacts} from '../tools/prover.mjs'
import {request} from '../tools/calculus.mjs'
const [p,k,j,t,x,y,w,l,r,a,b]=vars('p k j t x y w l r a b');
const f=eq(s(k),p),posk=lt(0,k),sq=M(p,mul(k,k),1);
const kp=obtain(j,eq(k,s(j)),mp(neg(eq(k,0)),use('pred_exists',k),intro(mp(eq(0,k),ne(0,k),sym()))),witnesses([0,j],rw(p,s(k),sym(),rw(k,s(j),'hyp','ring'))));
lemma('scope_negone_sq',[p,k],[f,posk],sq,kp);
const evenGoal=t=>all(w,imp(P(k,mul(2,t),w),M(p,w,1)));
const eBase=gen(w,intro(sameMod(p,w,1,zeroPower(k,w,setPower(k,mul(2,0),0,w,'ring')))));
const eIH=invoke([y],[P(k,mul(2,t),y)],M(p,y,1),[x]);
const eNewM=changeM(p,w,1,mul(x,mul(k,k)),mul(1,1),apply('nat_mod_eq_mul',[p,x,1,mul(k,k),1],[eIH,apply('scope_negone_sq',[p,k])]),sym(samePower(k,mul(2,s(t)),w,mul(x,mul(k,k)),'hyp',setPower(k,add(mul(2,t),2),mul(2,s(t)),mul(x,mul(k,k)),'ring',sumPower(k,mul(2,t),2,x,mul(k,k),'hyp',use('power_at_two',k))))),'ring');
const eStep=gen(w,intro(readPower(k,mul(2,t),x,eNewM)));
lemma('scope_negone_even_power',[p,k],[f,posk],all(t,evenGoal(t)),induct(t,eBase,eStep));
const oddGoal=M(p,w,k);
const evenResid=invoke([a,y],[P(k,mul(2,a),y)],M(p,y,1),[t,x],[],apply('scope_negone_even_power',[p,k]));
const oNew=changeM(p,w,k,mul(x,k),mul(1,k),apply('nat_mod_eq_mul_right',[p,x,1,k],[evenResid]),sym(samePower(k,s(mul(2,t)),w,mul(x,k),'hyp',setPower(k,add(mul(2,t),1),s(mul(2,t)),mul(x,k),'ring',sumPower(k,mul(2,t),1,x,k,'hyp',use('power_at_one',k))))),'ring');
lemma('scope_negone_odd_power',[p,k,t,w],[f,posk,P(k,s(mul(2,t)),w)],oddGoal,readPower(k,mul(2,t),x,oNew));

import {odd as oddFromNotEven} from '../tools/odd.mjs'
const pOdd=apply('nat_prime_odd_of_ne_two',[p]);
const pEq=invoke([a],[Q(p,2,a)],eq(add(mul(2,a),1),p),[l],[],apply('nat_two_mul_div_two_add_one_of_odd',[p],[pOdd]));
const evenEq=via(add(mul(2,l),1),rw(l,add(t,t),'hyp','ring'),pEq);
const oddEq=via(add(mul(2,l),1),rw(l,add(mul(2,t),1),'hyp','ring'),pEq);
const evenM=obtain(t,eq(l,add(t,t)),'hyp',change(v=>M(4,v,1),add(mul(4,t),1),p,evenEq,use('nat_mod_eq_modulus_mul_add',4,t,1)));
const oddM=obtain(t,eq(l,add(mul(2,t),1)),'hyp',change(v=>M(4,v,3),add(mul(4,t),3),p,oddEq,use('nat_mod_eq_modulus_mul_add',4,t,3)));
lemma('scope_prime_half_even',[p,l],[Pr(p),neg(eq(p,2)),Q(p,2,l),E(l)],M(4,p,1),evenM);
lemma('scope_prime_half_odd',[p,l],[Pr(p),neg(eq(p,2)),Q(p,2,l),O(l)],M(4,p,3),oddM);
const evPw=obtain(t,eq(l,add(t,t)),'hyp',invoke([a,x],[P(k,mul(2,a),x)],M(p,x,1),[t,w],[setPower(k,l,mul(2,t),w,via(add(t,t),'hyp','ring'),'hyp')],apply('scope_negone_even_power',[p,k])));
const odPw=obtain(t,eq(l,add(mul(2,t),1)),'hyp',apply('scope_negone_odd_power',[p,k,t,w],['hyp','hyp',setPower(k,l,s(mul(2,t)),w,via(add(mul(2,t),1),'hyp','ring'),'hyp')]));
lemma('scope_negone_even_by_parity',[p,k,l,w],[f,posk,P(k,l,w),E(l)],M(p,w,1),evPw);
lemma('scope_negone_odd_by_parity',[p,k,l,w],[f,posk,P(k,l,w),O(l)],M(p,w,k),odPw);
const pOne=bound(p),pNotOne=ne(1,p,pOne);
const actualPosk=pos(k,intro(mp(eq(1,p),pNotOne,via(s(k),rw(k,0,'hyp','rfl'),'hyp'))));
const kSmall=change(v=>lt(k,v),s(k),p,'hyp',refl(s(k)));
const notKOne=intro(mp(eq(p,2),'hyp',via(s(k),sym(),rw(k,1,'hyp','rfl'))));
const mOne=apply('scope_prime_half_even',[p,l]);
const mThree=apply('scope_prime_half_odd',[p,l]);
const evenNoThree=intro(mp(eq(1,3),ne(1,3,witness(1)),apply('nat_mod_eq_eq_of_lt_of_lt',[4,1,3],[mtrans(4,1,p,3,msym(4,p,1,mOne),'hyp'),witness(2),witness(0)])));
lemma('scope_prime_half_even_not_three',[p,l],[Pr(p),neg(eq(p,2)),Q(p,2,l),E(l)],neg(M(4,p,3)),evenNoThree);
const powOdd=apply('scope_negone_odd_by_parity',[p,k,l,w],['hyp',actualPosk]);
const powEven=apply('scope_negone_even_by_parity',[p,k,l,w],['hyp',actualPosk]);
const oddNotOne=mp(eq(k,1),notKOne,apply('nat_mod_eq_eq_of_lt_of_lt',[p,k,1],[mtrans(p,k,w,1,msym(p,w,k,powOdd),'hyp'),kSmall,pOne]));
const oddAs=oddFromNotEven(l);
const oddForward=have(O(l),oddAs,absurd(oddNotOne));
const oddReverse=have(O(l),oddAs,absurd(mp(M(4,p,3),'hyp',mThree)));
const claim=iff(M(p,w,1),neg(M(4,p,3)));
const common=[Pr(p),f,Q(p,2,l),P(k,l,w),neg(eq(p,2))];
lemma('scope_negone_mod_four_odd_prime',[p,k,l,w],common,claim,both(intro(cases(neg(M(4,p,3)),E(l),apply('scope_prime_half_even_not_three',[p,l]),oddForward)),intro(cases(M(p,w,1),E(l),powEven,oddReverse))));

const kOne=mp(eq(s(k),2),['inj',k,1],via(p,'hyp','hyp'));
const onePow=spec(a,P(1,a,1),l,use('power_one_base'));
const powerOneEq=samePower(k,l,w,1,'hyp',change(v=>P(v,l,1),1,k,sym(kOne),onePow));
const powTwo=sameMod(p,w,1,powerOneEq);
const modTwoNoThree=intro(mp(eq(2,3),ne(2,3,witness(0)),apply('nat_mod_eq_eq_of_lt_of_lt',[4,2,3],[change(v=>M(4,v,3),p,2,'hyp','hyp'),witness(1),witness(0)])));
lemma('scope_negone_mod_four',[p,k,l,w],[Pr(p),f,Q(p,2,l),P(k,l,w)],claim,cases(claim,eq(p,2),both(intro(modTwoNoThree),intro(powTwo)),apply('scope_negone_mod_four_odd_prime',[p,k,l,w])));

import {readFileSync} from 'node:fs'
import {lower,instantiate} from '../tools/calculus.mjs'
function liftRaw(f,ctx=[]){if(!Array.isArray(f))return f;const [op,...a]=f;if(op==='v')return ctx[a[0]];if(op==='all'||op==='ex'){const x=v('bound_'+ctx.length);return (op==='all'?all:ex)(x,liftRaw(a[0],[x,...ctx]))}return [op,...a.map(x=>liftRaw(x,ctx))]}
const original=JSON.parse(readFileSync('.work/quadratic-original-full-target.json'));
const priorBundle=liftRaw(original);
const beta=priorBundle[1],criterion=priorBundle[2][1],dichotomy=priorBundle[2][2];
let core=criterion,formal=[];for(let j=0;j<4;j++){formal.push(core.x);core=core.args[0]}
const project=left(dichotomy,right(beta));
const criterionAt=instantiate(formal,core,[k,p,l,w],project);
const kNz=intro(mp(eq(k,0),intro(mp(eq(0,k),ne(0,k,actualPosk),sym())),apply('nat_mod_eq_eq_of_lt_of_lt',[p,k,0],['hyp',kSmall,leLt(0,1,p,zero(1),pOne)])));
const sqRoot=v('square root'),Sq=ex(sqRoot,M(p,mul(sqRoot,sqRoot),k));
const law=ap(criterionAt,[Pr(p),'hyp'],[neg(M(p,k,0)),kNz],[Q(p,2,l),'hyp'],[P(k,l,w),'hyp']);
const modLaw=apply('scope_negone_mod_four',[p,k,l,w]);
const result=iff(Sq,neg(M(4,p,3)));
const eqProof=both(intro(forward(M(p,w,1),neg(M(4,p,3)),modLaw,forward(Sq,M(p,w,1),law,'hyp'))),intro(reverse(Sq,M(p,w,1),law,reverse(M(p,w,1),neg(M(4,p,3)),modLaw,'hyp'))));
const premises=[Pr(p),f,Q(p,2,l),P(k,l,w)];
lemma('scope_negone_linked',[],[priorBundle],every([p,k,l,w],premises.reduceRight((r,h)=>imp(h,r),result)),gens([p,k,l,w],intros(premises.length,eqProof)));
const proof=request('scope_negone_linked'),task=['pa',proof[1],'?'];console.log('bytes',JSON.stringify(proof).length);const worker=prover([]);try{const r=(await worker.trials(task,[proof[2]])).results[0];console.log('linked',r.ok,JSON.stringify(r.issues?.map(i=>({reason:i.reason,path:i.path,goal:i.goal}))??[]).slice(0,4000));if(process.argv.includes('--verify')&&r.ok){const now=Date.now(),v=await worker.verify(task,proof,{retainArtifacts:true,receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!v.ok)throw Error('official verification failed');saveResult(v,'.work/quadratic-negone-checked');installReplayArtifacts(v,'.work/quadratic-negone-checked');console.log('checked',Date.now()-now,v.evidence.sha256.task)}}finally{await worker.close()}
