// Pure arithmetic support for the paired prime-factor DP invariants.
import '../../tools/proofs.mjs';
import {Eligible}from'./primitive-table-stage.mjs';
import {vars,s,add,mul,eq,lt,le,neg,and,conj,all,imp,gen,intro,intros,obtain,unpack,witness,both,pack,have,invoke,lemma,request,apply,use,mp,cases,sym,via,rw}from'../../tools/calculus.mjs';
import {divides as D,prime as Pr}from'../../tools/sequence.mjs';
import {refl,trans,weaken,convert,times,ltLe,ne,change,unsucc,succLe,posPred,timesLt,plusLt}from'../../tools/order.mjs';
import {bound,primeSplit}from'../../tools/prime.mjs';
import {mulDivides,dividesMul}from'../../tools/scaling.mjs';
import {dividesThrough}from'../../tools/euclid.mjs';
import {pos,forward,iff}from'../../tools/divisibility.mjs';
import {mulCancel}from'../../tools/mod-cancel.mjs';
import {pathToFileURL}from'node:url';
import {json,here,sha,line}from'../../tools/environment.mjs';
import {prover,saveResult,installReplayArtifacts}from'../../tools/prover.mjs';
const[K,i,j,d,p,q,r,t,z,w,v,e,f]=vars('goodK goodI goodJ goodD goodP goodQ goodR goodT goodZ goodW goodV goodE goodF');
const GoodPrefix=(K,i,d)=>{const r=vars('gpPrime')[0];return all(r,imp(le(r,i),imp(Pr(r),imp(D(r,K),D(r,d)))))};
const useGood=(K,i,d,r,h='hyp',hp='hyp',hk='hyp',good='hyp')=>{const z=vars('gpFresh')[0];return invoke([z],[le(z,i),Pr(z),D(z,K)],D(z,d),[r],[h,hp,hk],good)};
lemma('primitive_good_top',[K,i],[],GoodPrefix(K,i,K),gen(r,intros(3,'hyp')));
lemma('primitive_good_prefix',[K,i,j,d],[le(i,j),GoodPrefix(K,j,d)],GoodPrefix(K,i,d),gen(r,intros(3,useGood(K,j,d,r,trans(r,i,j)))));
lemma('primitive_good_active',[K,i,d],[GoodPrefix(K,s(i),d),Pr(s(i)),D(s(i),K)],D(s(i),d),useGood(K,s(i),d,s(i),refl(s(i))));
const pd=useGood(K,s(i),d,r,trans(r,i,s(i),'hyp',use('le_succ',i)));
const rne=ne(r,s(i),ltLe(r,i,s(i),'hyp','hyp')); // Replace by strict after converting r≤i into r<i+1 below.
const rStrict=succLe(r,i,'hyp');
const noDiv=intro(mp(eq(r,s(i)),ne(r,s(i),rStrict),forward(D(r,s(i)),eq(r,s(i)),apply('nat_prime_dvd_prime_iff_eq',[r,s(i)]))));
const qDiv=have(neg(D(r,s(i))),noDiv,primeSplit(r,s(i),q,'hyp',change(t=>D(r,t),d,mul(s(i),q),'hyp',pd)));
lemma('primitive_good_quotient',[K,i,d,q],[GoodPrefix(K,s(i),d),Pr(s(i)),eq(d,mul(s(i),q))],GoodPrefix(K,i,q),gen(r,intros(3,qDiv)));
lemma('primitive_good_multiple',[K,i,d,q],[GoodPrefix(K,i,d)],GoodPrefix(K,i,mul(q,d)),gen(r,intros(3,dividesMul(r,q,d,useGood(K,i,d,r)))));
const ep=s(i),eligible=(d)=>Eligible(K,ep,d),parts=d=>[Pr(ep),D(ep,K),D(ep,d)];
lemma('primitive_eligible_scaled',[K,i,d,q],[GoodPrefix(K,s(i),d)],iff(eligible(d),eligible(mul(q,d))),both(intro(unpack(parts(d),'hyp',pack('hyp','hyp',dividesMul(ep,q,d,'hyp')))),intro(unpack(parts(mul(q,d)),'hyp',pack('hyp','hyp',useGood(K,s(i),d,ep,refl(ep)))))));
const noQ=intro(mp(eq(0,d),ne(0,d,'hyp'),sym(via(mul(p,q),'hyp',rw(q,0,'hyp')))));
lemma('primitive_quotient_positive',[p,d,q],[lt(0,d),eq(d,mul(p,q))],lt(0,q),pos(q,noQ));
lemma('primitive_quotient_le',[p,d,q],[lt(0,p),eq(d,mul(p,q))],le(q,d),convert(q,d,mul(1,q),mul(p,q),times(1,p,q,q,'hyp',refl(q)),'ring',sym()));
const L=add(mul(p,f),e),R=add(mul(p,e),f),leftTerm=add(mul(f,q),add(f,e)),rightTerm=add(mul(e,q),add(f,e));
const leftEq=rw(p,s(q),'hyp','ring'),rightEq=rw(p,s(q),'hyp','ring');
const scaled=plusLt(mul(f,q),mul(e,q),add(f,e),add(f,e),timesLt(f,e,q,q,'hyp',unsucc(1,q,change(t=>lt(1,t),p,s(q),'hyp','hyp')),refl(q)),refl(add(f,e)));
lemma('primitive_scaled_difference',[p,e,f],[lt(1,p),lt(f,e)],lt(L,R),obtain(q,eq(p,s(q)),posPred(p,weaken(1,p)),change(t=>lt(L,t),rightTerm,R,rightEq,change(t=>lt(t,rightTerm),leftTerm,L,leftEq,scaled))));
const Slack=(q,e,d)=>imp(D(e,d),D(mul(e,q),d));

// For divisibility slack d=e*z, d_large=r*d, e*q*w=d_large, cancel e.
const cancelE=mulCancel(mul(q,w),mul(r,z),e,via(mul(mul(e,q),w),'ring',d,'hyp',mul(r,t),'hyp',mul(r,mul(e,z)),rw(t,mul(e,z),sym(),'ring'),'ring'),intro(mp(eq(0,e),ne(0,e),sym())));
const qDivRZ=witness(w,cancelE);
const qNotR=intro(mp(eq(q,r),'hyp',forward(D(q,r),eq(q,r),apply('nat_prime_dvd_prime_iff_eq',[q,r]))));
const propagate=obtain(z,eq(mul(e,z),t),'hyp',obtain(w,eq(mul(mul(e,q),w),d),mp(D(e,d),'hyp',change(j=>D(e,j),mul(r,t),d,sym(),dividesMul(e,r,t,'hyp'))),obtain(v,eq(mul(q,v),z),primeSplit(q,r,z,'hyp',qDivRZ),witness(v,via(mul(e,mul(q,v)),'ring',mul(e,z),rw(z,mul(q,v),sym(),'ring'),'hyp')))));
// Explicitly install q∤r before Euclidean cancellation; all variables are natural.
lemma('primitive_slack_other_factor',[q,r,e,d,t],[Pr(q),Pr(r),neg(eq(q,r)),lt(0,e),eq(d,mul(r,t)),Slack(q,e,d)],Slack(q,e,t),intro(have(neg(D(q,r)),qNotR,propagate)));
const cancelQ=mulCancel(mul(e,z),t,q,via(mul(mul(e,q),z),'ring',d,'hyp',mul(q,t),'hyp','ring'),intro(mp(eq(0,q),ne(0,q),sym())));
const shrink=obtain(z,eq(mul(mul(e,q),z),d),mp(D(e,d),'hyp'),witness(z,cancelQ));
lemma('primitive_slack_remove_factor',[q,e,d,t],[lt(0,q),eq(d,mul(q,t)),Slack(q,e,d)],iff(D(e,d),D(e,t)),both(intro(shrink),intro(change(j=>D(e,j),mul(q,t),d,sym(),dividesMul(e,q,t,'hyp')))));
const names=['primitive_good_top','primitive_good_prefix','primitive_good_active','primitive_good_quotient','primitive_good_multiple','primitive_eligible_scaled','primitive_quotient_positive','primitive_quotient_le','primitive_scaled_difference','primitive_slack_other_factor','primitive_slack_remove_factor'];
export {GoodPrefix,useGood,Slack};
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){const pa=json('pa.json'),known=new Set(pa.map(e=>e[0])),worker=prover(pa);try{for(const name of names.slice(Number(process.env.PRIMITIVE_STAGE_FROM??0))){const req=request(name);if(req[2][0]==='library')req[2][1]=req[2][1].filter(e=>!known.has(e[0]));const task=['pa',req[1],'?'],id=name+'_'+sha(line(task)).slice(0,16),result=await worker.verify(task,req,{retainArtifacts:true});if(!result.ok){console.log(JSON.stringify(result).slice(0,3000));throw Error('PA checker rejected '+name)}const dir=here('.work/primitive-progression-stage',id);saveResult(result,dir);installReplayArtifacts(result,dir);console.log('VERIFIED PA PREREQUISITE',name,id)}}finally{await worker.close()}}



