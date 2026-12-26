import '../../tools/proofs.mjs';
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,ap,spec,pack,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,rw,lemma as registerLemma,apply,use,have,invoke,induct,absurd,cases,request} from '../../tools/calculus.mjs';
import {refl,zero,fromEq,trans,plus,times,cancel,prev,succLe,opposite,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelLt,cancelMulLt,posSucc} from '../../tools/order.mjs';
import {divides as D} from '../../tools/sequence.mjs';
import {coprime as C,modEq as M,power as P,totient as Tot,division as Div} from '../../tools/graphs.mjs';
import {prover,saveResult} from '../../tools/prover.mjs';
import {pos,iff,forward,reverse,factor,addCan,dvdLE} from '../../tools/divisibility.mjs';
import {readPower,samePower} from '../../tools/recursion.mjs';
import {sumPower,setPower,zeroPower} from '../../tools/power.mjs';
import {msym,mtrans,changeM} from '../../tools/modular.mjs';
function debugU(t,path=[]){if(t===undefined)return path;if(Array.isArray(t)){for(let i=0;i<t.length;i++){const q=debugU(t[i],[...path,i]);if(q)return q}}else if(t&&t.op){for(let i=0;i<t.args.length;i++){const q=debugU(t.args[i],[...path,'args',i]);if(q)return q}}}
const lemma=(name,xs,hs,g,p)=>{const q=debugU(p);if(q)console.log('undefined in',name,q);console.log('register',name);return registerLemma(name,xs,hs,g,p)};
const [n,k,i,j,d,l,a,x,y,z,t,q,r]=vars('n k i j d l a x y z t q r');
const Per=(n,k)=>{let [a,x]=vars('base value');return every([a,x],impl(C(n,a),P(a,k,x),M(n,x,1)))};
const Cand=(n,k)=>and(lt(0,k),Per(n,k));
const least=(n,k)=>{let j=v('other');return and(Cand(n,k),all(j,imp(Cand(n,j),le(k,j))))};
const lam=(n,k)=>and(imp(eq(n,0),eq(k,0)),imp(lt(0,n),least(n,k)));
const noMin=n=>{let o=v('least');return neg(ex(o,least(n,o)))};
const noSmall=(n,k)=>{let o=v('small');return all(o,imp(le(o,k),neg(Cand(n,o))))};
const noGoal=k=>imp(noMin(n),noSmall(n,k));
const base= intros(1,gen(i,intros(2, conflict(0,i,left(Per(n,i)), 'hyp'))));
const getNo=(u,p)=>{let o=v('small');return invoke([o],[le(o,k)],neg(Cand(n,o)),[u],[p],mp(noMin(n),'hyp','hyp'))};
const ijGoal=le(i,j);
const leastI=both('hyp',gen(j,intro(cases(ijGoal,le(j,k),absurd(mp(Cand(n,j),getNo(j,'hyp'),'hyp')), trans(i,s(k),j,'hyp',notLe(j,k,'hyp'))))));
const noStep=intro(gen(i,intros(2,cases('bot',le(i,k),mp(Cand(n,i),getNo(i,'hyp'),'hyp'),
  have(le(s(k),i),notLe(i,k,'hyp'),mp(ex(l,least(n,l)),'hyp',witness(i,leastI)))))));
lemma('carm_no_candidate_without_least',[n],[],all(k,noGoal(k)),induct(k,base,noStep));
const o=v('upper');const total=['dne',intro(mp(Cand(n,k),invoke([i],[le(i,k)],neg(Cand(n,i)),[k],[refl(k)],mp(noMin(n),spec(o,noGoal(o),k,use('carm_no_candidate_without_least',n)),'hyp')),'hyp'))];
lemma('carm_least_from_candidate',[n,k],[Cand(n,k)],ex(l,least(n,l)),total);
const p1=left(Per(n,l),left(all(j,imp(Cand(n,j),le(l,j))), 'hyp'));
const leastCand=(n,l)=>{let j=v('other');return left(all(j,imp(Cand(n,j),le(l,j))));};
const leastLe=(n,l,j,d='hyp',e='hyp')=>{let i=v('other');return invoke([i],[Cand(n,i)],le(l,i),[j],[e],right(Cand(n,l),d))};
lemma('carm_least_unique',[n,k,l],[least(n,k),least(n,l)],eq(k,l),eqLE(k,l,leastLe(n,k,l,'hyp',leastCand(n,l)),leastLe(n,l,k,'hyp',leastCand(n,k))));
const [en,ea,ek,exv]=vars('euler modulus base totient power');const E=every([en,ea,ek,exv],impl(C(en,ea),Tot(en,ek),P(ea,ek,exv),M(en,exv,1)));
const candTot=both(apply('totient_positive',[n,k]),gens([a,x],intros(2,invoke([en,ea,ek,exv],[C(en,ea),Tot(en,ek),P(ea,ek,exv)],M(en,exv,1),[n,a,k,x],['hyp','hyp','hyp'],'hyp'))));
lemma('carm_total_given_euler',[n],[E],ex(l,lam(n,l)),cases(ex(l,lam(n,l)),eq(n,0),
  witness(0,both(intro('rfl'),intro(absurd(conflict(0,n,'hyp',fromEq(n,0,'hyp')))))),
  obtain(k,Tot(n,k),use('totient_total',n),have(lt(0,n),pos(n,'hyp'),obtain(l,least(n,l),apply('carm_least_from_candidate',[n,k],[candTot]),witness(l,both(intro(absurd(mp(eq(n,0),'hyp','hyp'))),intro('hyp'))))))));
const ab=[n,a,l,k,z,x,y];
const sumP=sumPower(a,k,l,x,z,'hyp','hyp');
const sumEq=samePower(a,add(k,l),y,mul(x,z),'hyp',sumP);
lemma('carm_period_add',ab,[M(n,z,1),P(a,l,z),P(a,k,x),P(a,add(k,l),y)],M(n,y,x),
  changeM(n,y,x,mul(x,z),mul(x,1),apply('nat_mod_eq_mul_left',[n,z,1,x],['hyp']),sym(sumEq),'ring'));
const periodGoal=q=>all(y,imp(P(a,add(k,mul(q,l)),y),M(n,y,x)));
const periodBase=gen(y,intro(changeM(n,y,x,x,x,use('nat_mod_eq_refl',n,x),samePower(a,k,x,y,'hyp',setPower(a,add(k,mul(0,l)),k,y,'ring')),'ring')));
const pre=add(k,mul(q,l)), u=v('previous value'),u0=v('induction value');
const periodIH=invoke([u0],[P(a,pre,u0)],M(n,u0,x),[u]);
const periodStep=gen(y,intro(readPower(a,pre,u,mtrans(n,y,u,x,apply('carm_period_add',[n,a,l,pre,z,u,y],['hyp','hyp','hyp',setPower(a,add(k,mul(s(q),l)),add(pre,l),y,'ring')]),periodIH))));
lemma('carm_period_multiple',[n,a,l,k,z,x],[M(n,z,1),P(a,l,z),P(a,k,x)],all(q,periodGoal(q)),induct(q,periodBase,periodStep));
function perAt(n,k,a,x,h='hyp',c='hyp',p='hyp'){let [b,w]=vars('base val');return invoke([b,w],[C(n,b),P(b,k,w)],M(n,w,1),[a,x],[c,p],h)}
const idx=v('index');const remP=readPower(a,l,z,readPower(a,k,x,
  have(M(n,z,1),perAt(n,l,a,z),have(M(n,x,1),perAt(n,k,a,x),
    have(M(n,x,y),invoke([u0],[P(a,add(r,mul(q,l)),u0)],M(n,u0,y),[x],[setPower(a,k,add(r,mul(q,l)),x,via(add(mul(l,q),r),sym(right(lt(r,l))),'ring'))],
      spec(idx,all(u0,imp(P(a,add(r,mul(idx,l)),u0),M(n,u0,y))),q,apply('carm_period_multiple',[n,a,l,r,z,y],['hyp','hyp','hyp']))),
      mtrans(n,y,x,1,msym(n,x,y,'hyp'),'hyp'))))));
lemma('carm_period_remainder',[n,l,k,q,r],[Per(n,l),Per(n,k),Div(k,l,q,r)],Per(n,r),gens([a,y],intros(2,remP)));
const leastPer=(n,l)=>right(lt(0,l),leastCand(n,l)),leastPos=(n,l)=>left(Per(n,l),leastCand(n,l));
const directDvd=witness(q,via(add(mul(l,q),r),rw(r,0,'hyp'),right(lt(r,l))));
const nonzeroDvd=have(Cand(n,r),both(pos(r,'hyp'),apply('carm_period_remainder',[n,l,k,q,r],[leastPer(n,l),'hyp','hyp'])),absurd(conflict(r,l,left(eq(add(mul(l,q),r),k)),leastLe(n,l,r))));
lemma('carm_least_divides_period',[n,l,k],[least(n,l),Per(n,k)],D(l,k),
  obtainAll([q,r],Div(k,l,q,r),apply('division_total',[k,l],[leastPos(n,l)]),cases(D(l,k),eq(r,0),directDvd,nonzeroDvd)));
const lamPos=(n,l,h='hyp',p='hyp')=>mp(lt(0,n),right(imp(eq(n,0),eq(l,0)),h),p);
const lamZero=(n,l,h='hyp',p='hyp')=>mp(eq(n,0),left(imp(lt(0,n),least(n,l)),h),p);
lemma('carm_lambda_unique',[n,k,l],[lam(n,k),lam(n,l)],eq(k,l),
  cases(eq(k,l),eq(n,0),via(0,lamZero(n,k),sym(lamZero(n,l))),apply('carm_least_unique',[n,k,l],[lamPos(n,k,'hyp',pos(n)),lamPos(n,l,'hyp',pos(n))])));
const totZero=apply('coprime_count_at_zero',[0,k],[change(t=>Tot(t,k),n,0,'hyp','hyp')]);
const zeroCase=witness(0,via(0,'ring',sym(totZero)));
const zeroCaseD=change(t=>D(t,k),0,l,sym(lamZero(n,l)),zeroCase);
const totPeriod=gens([a,x],intros(2,invoke([en,ea,ek,exv],[C(en,ea),Tot(en,ek),P(ea,ek,exv)],M(en,exv,1),[n,a,k,x],['hyp','hyp','hyp'],'hyp')));
lemma('carm_lambda_dvd_totient',[n,l,k],[E,lam(n,l),Tot(n,k)],D(l,k),cases(D(l,k),eq(n,0),zeroCaseD,apply('carm_least_divides_period',[n,l,k],[lamPos(n,l,'hyp',pos(n)),totPeriod])));
const lamPer=(n,l)=>{let j=v('other');return right(lt(0,l),left(all(j,imp(Cand(n,j),le(l,j))),lamPos(n,l,'hyp',pos(n))))};
const zeroPer=gens([a,x],intros(2,changeM(n,x,1,1,1,use('nat_mod_eq_refl',n,1),sym(zeroPower(a,x,setPower(a,l,0,x,lamZero(n,l)))),'ring')));
lemma('carm_lambda_is_period',[n,l],[lam(n,l)],Per(n,l),cases(Per(n,l),eq(n,0),zeroPer,lamPer(n,l)));
const projection5=every([n,l],imp(lam(n,l),Per(n,l)));
const projection1=all(n,ex(l,lam(n,l)));
const projection2=every([n,k,l],impl(lam(n,k),lam(n,l),eq(k,l)));
const projection3=every([n,l,k],impl(lam(n,l),Tot(n,k),D(l,k)));
const projection4=every([n,l,k],impl(least(n,l),Per(n,k),D(l,k)));
lemma('scope_carmichael_full',[ ],[E],conj(projection1,projection2,projection3,projection4,projection5),
  pack(gen(n,apply('carm_total_given_euler',[n],['hyp'])),use('carm_lambda_unique'),gens([n,l,k],intros(2,apply('carm_lambda_dvd_totient',[n,l,k],['hyp','hyp','hyp']))),use('carm_least_divides_period'),use('carm_lambda_is_period')));
function findU(t,path=[]){if(t===undefined)return path;if(Array.isArray(t)){for(let i=0;i<t.length;i++){const q=findU(t[i],[...path,i]);if(q)return q}}else if(t&&t.op){for(let i=0;i<t.args.length;i++){const q=findU(t.args[i],[...path,'args',i]);if(q)return q}}}
const proof=request('scope_carmichael_full'),task=['pa',proof[1],'?'];console.log('candidate bytes',JSON.stringify(proof).length);
const worker=prover([]);try {const r=await worker.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a',retainArtifacts:true});if(!r.ok){console.log(JSON.stringify(r.trial?.issues?.map(i=>({reason:i.reason,path:i.path}))??r.trial));process.exitCode=1}else{saveResult(r,'.work/nat-carmichael138/full5');console.log('checked',r.evidence.sha256.task)}}finally{await worker.close()}







