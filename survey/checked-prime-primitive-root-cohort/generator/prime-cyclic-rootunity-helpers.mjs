import '../tools/proofs.mjs'
import {vars,v,s,add,mul,eq,lt,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,ap,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr,request,pack,entries} from '../tools/calculus.mjs'
import {zero,refl,strict,ne,posSucc,change,ltLe,leLt,weaken,succLe,unsucc,conflict} from '../tools/order.mjs'
import {entry} from '../tools/sequence.mjs'
import {readEntry,sameEntry} from '../tools/entry.mjs'
import {appendCode,copyEntry} from '../tools/append.mjs'
import {tabulate,tabulated,valid,readValid,readBack} from '../tools/tabulate.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
const [A,B,x,n,z,a,b,c,d,i,j,u,w,t,p,q,r,g,h,T,S,Y,Z,C,D]=vars('A B x n z trace stride next nextStride i j u w t p q r g h T S Y Z C D');
const coeff=(A,B,i,c)=>entry(A,B,i,c);
const step=(x,u,c)=>add(mul(u,x),c);
const rules=(A,B,x,a,b,n)=>{const [i,u,c]=vars('i v coeff');return every([i,u,c],impl(lt(i,n),entry(a,b,i,u),entry(A,B,i,c),entry(a,b,s(i),step(x,u,c))))};
const H=(A,B,x,n,z)=>{const [a,b]=vars('horner code stride');return exists([a,b],conj(entry(a,b,0,0),rules(A,B,x,a,b,n),entry(a,b,n,z)))};
const openH=(A,B,x,n,z,a,b,body,proof='hyp')=>obtainAll([a,b],conj(entry(a,b,0,0),rules(A,B,x,a,b,n),entry(a,b,n,z)),proof,unpack([entry(a,b,0,0),rules(A,B,x,a,b,n),entry(a,b,n,z)],'hyp',body));
const next=(A,B,x,a,b,n,i,u,c,p,q,r,h)=>{const [j,w,t]=vars('index value coefficient');return invoke([j,w,t],[lt(j,n),entry(a,b,j,w),entry(A,B,j,t)],entry(a,b,s(j),step(x,w,t)),[i,u,c],[p,q,r],h)};
const initial=both(posSucc(mul(1,0)),witness(0,'ring'));
const base=gens([i,u,c],intros(3,absurd(conflict(i,0,'hyp',zero(i)))));
console.log('H base');lemma('horner_start',[A,B,x],[],H(A,B,x,0,0),witnesses([0,0],pack(initial,base,initial)));
lemma('horner_zero',[A,B,x,z],[H(A,B,x,0,z)],eq(z,0),openH(A,B,x,0,z,a,b,sameEntry(a,b,0,z,0)));
const copying=(i,v,p,h)=>copyEntry(a,b,T,S,s(n),i,v,p,h);
const newLast=change(t=>entry(T,S,t,u),i,n,'hyp','hyp');
const eqOld=sameEntry(T,S,n,z,u,copying(n,z,refl(s(n)),'hyp'),newLast);
const eqCoeff=sameEntry(A,B,n,c,d,'hyp',change(t=>entry(A,B,t,d),i,n,'hyp','hyp'));
const lastVal=change(t=>entry(T,S,s(i),t),step(x,z,c),step(x,u,d),
  via(step(x,u,c),congr(t,step(x,t,c),z,u,eqOld),congr(t,step(x,u,t),c,d,eqCoeff)),
  change(t=>entry(T,S,s(t),step(x,z,c)),n,i,sym(),'hyp'));
const prior=have(lt(i,n),strict(i,n,unsucc(i,n)),copying(s(i),step(x,u,d),succLe(s(i),n),
  next(A,B,x,a,b,n,i,u,d,'hyp',readBack(a,b,T,S,s(n),i,u),'hyp')));
const extend=gens([i,u,d],intros(3,cases(entry(T,S,s(i),step(x,u,d)),eq(i,n),lastVal,prior)));
console.log('H step');lemma('horner_step',[A,B,x,n,z,c],[H(A,B,x,n,z),entry(A,B,n,c)],H(A,B,x,s(n),step(x,z,c)),
  openH(A,B,x,n,z,a,b,appendCode(a,b,s(n),step(x,z,c),T,S,witnesses([T,S],pack(copying(0,0,posSucc(n)),extend,'hyp')))));
const coefPrior=v("past coeff");const before=gens([i,u,coefPrior],intros(3,next(A,B,x,a,b,s(n),i,u,coefPrior,ltLe(i,n,s(n),'hyp',weaken(n,s(n),refl(s(n)))),'hyp','hyp')));
const earlier=(w)=>witnesses([a,b],pack('hyp',before,'hyp'));
const peelEq=sameEntry(a,b,s(n),z,step(x,w,c),'hyp',next(A,B,x,a,b,s(n),n,w,c,refl(s(n)),'hyp','hyp'));
console.log('H peel');lemma('horner_peel',[A,B,x,n,z,c],[H(A,B,x,s(n),z),entry(A,B,n,c)],ex(w,and(H(A,B,x,n,w),eq(z,step(x,w,c)))),
  openH(A,B,x,s(n),z,a,b,obtain(w,entry(a,b,n,w),readEntry(a,b,n),witness(w,both(earlier(w),peelEq)))));
const readH=(A,B,x,n,z,body)=>obtain(z,H(A,B,x,n,z),use('horner_total',A,B,x,n),body);
const peelH=(A,B,x,n,z,c,w,body,p,q)=>obtain(w,and(H(A,B,x,n,w),eq(z,step(x,w,c))),apply('horner_peel',[A,B,x,n,z,c],[p,q]),unpack([H(A,B,x,n,w),eq(z,step(x,w,c))],'hyp',body));
console.log('H total');lemma('horner_total',[A,B,x],[],all(n,ex(z,H(A,B,x,n,z))),induct(n,witness(0,use('horner_start',A,B,x)),
  obtain(z,H(A,B,x,n,z),'hyp',obtain(c,entry(A,B,n,c),readEntry(A,B,n),witness(step(x,z,c),apply('horner_step',[A,B,x,n,z,c]))))));
const uniqGoal=(A,B,x,n)=>{const [z,w]=vars('z w');return every([z,w],impl(H(A,B,x,n,z),H(A,B,x,n,w),eq(z,w)))};
const [p0,q0]=vars('past1 past2');
const ih=(p,q)=>invoke([p0,q0],[H(A,B,x,n,p0),H(A,B,x,n,q0)],eq(p0,q0),[p,q]);
const eqSame=via(step(x,u,c),'hyp',step(x,t,c),congr(p0,step(x,p0,c),u,t,ih(u,t)),sym());
console.log('H unique');lemma('horner_unique',[A,B,x],[],all(n,uniqGoal(A,B,x,n)),induct(n,
  gens([z,w],intros(2,via(0,apply('horner_zero',[A,B,x,z]),sym(apply('horner_zero',[A,B,x,w]))))),
  gens([z,w],intros(2,obtain(c,entry(A,B,n,c),readEntry(A,B,n),peelH(A,B,x,n,z,c,u,peelH(A,B,x,n,w,c,t,eqSame)))))));
const hEq=(A,B,x,n,z,w,p,q)=>{const [i,a,b]=vars('len val1 val2');return invoke([a,b],[H(A,B,x,n,a),H(A,B,x,n,b)],eq(a,b),[z,w],[p,q],spec(i,uniqGoal(A,B,x,i),n,use('horner_unique',A,B,x)))};
const hAt=(A,B,x,n,z,w,c,p,q,r)=>hEq(A,B,x,s(n),w,step(x,z,c),q,apply('horner_step',[A,B,x,n,z,c],[p,r]));
const coefs=(A,B,r)=>(i,z)=>H(A,B,r,s(i),z);
const CP=(A,B,r,C,D,n)=>valid(coefs(A,B,r),C,D,n);
console.log('H tabulate');tabulate('horner_division_coefficients',[A,B,r],coefs(A,B,r));
const synthTable=gen(i,intro(obtain(z,H(A,B,r,s(i),z),use('horner_total',A,B,r,s(i)),witness(z,'hyp'))));
lemma('horner_synthetic_total',[A,B,r,n],[],exists([C,D],CP(A,B,r,C,D,n)),tabulated('horner_division_coefficients',[A,B,r],coefs(A,B,r),n,synthTable));
const pref=n=>{const [i,c]=vars('pastIndex pastValue');return gens([i,c],intros(2,readValid(coefs(A,B,r),C,D,s(n),i,c,ltLe(i,n,s(n),'hyp',weaken(n,s(n),refl(s(n)))),'hyp')))};
const synGoal=(A,B,r,C,D,x,n)=>{const [p,q,z]=vars('eval evalroot evalquot');return impl(CP(A,B,r,C,D,n),every([p,q,z],impl(H(A,B,x,s(n),p),H(A,B,r,s(n),q),H(C,D,x,n,z),eq(add(p,mul(r,z)),add(q,mul(x,z))))))};
const pEq= hAt(A,B,x,0,0,p,c,use('horner_start',A,B,x),'hyp','hyp');
const qEq= hAt(A,B,r,0,0,q,c,use('horner_start',A,B,r),'hyp','hyp');
const baseSyn=intro(gens([p,q,z],intros(3,obtain(c,entry(A,B,0,c),readEntry(A,B,0),
  have(eq(z,0),apply('horner_zero',[C,D,x,z]),have(eq(p,step(x,0,c)),pEq,have(eq(q,step(r,0,c)),qEq,
    rw(z,0,'hyp',rw(p,step(x,0,c),'hyp',rw(q,step(r,0,c),'hyp'))))))))));
const ihSyn=invoke([p0,q0,t],[H(A,B,x,s(n),p0),H(A,B,r,s(n),q0),H(C,D,x,n,t)],eq(add(p0,mul(r,t)),add(q0,mul(x,t))),
  [u,w,g],['hyp','hyp','hyp'],mp(CP(A,B,r,C,D,n),'hyp',pref(n)));
const coeffLast=readValid(coefs(A,B,r),C,D,s(n),n,d,refl(s(n)),'hyp');
const dEq=hEq(A,B,r,s(n),d,w,coeffLast,'hyp');
const evalEq=eq(add(u,mul(r,g)),add(w,mul(x,g)));
const finalEq=via(add(add(mul(u,x),c),mul(r,add(mul(g,x),w))),rw(p,step(x,u,c),'hyp',rw(z,step(x,g,d),'hyp',rw(d,w,'hyp'))),
  add(add(mul(w,r),c),mul(x,add(mul(g,x),w))),
  via(add(mul(add(u,mul(r,g)),x),add(c,mul(r,w))),'ring',
      add(mul(add(w,mul(x,g)),x),add(c,mul(r,w))),congr(t,add(mul(t,x),add(c,mul(r,w))),add(u,mul(r,g)),add(w,mul(x,g)),'hyp'),'ring'),
  sym(rw(q,step(r,w,c),'hyp',rw(z,step(x,g,d),'hyp',rw(d,w,'hyp')))));
const synthStep=intro(gens([p,q,z],intros(3,
  obtain(c,entry(A,B,s(n),c),readEntry(A,B,s(n)),obtain(d,entry(C,D,n,d),readEntry(C,D,n),
    peelH(A,B,x,s(n),p,c,u,peelH(A,B,r,s(n),q,c,w,peelH(C,D,x,n,z,d,g,
      have(eq(d,w),dEq,have(evalEq,ihSyn,finalEq))))))))));
console.log('H synthetic');lemma('horner_synthetic_identity',[A,B,r,C,D,x],[],all(n,synGoal(A,B,r,C,D,x,n)),induct(n,baseSyn,synthStep));
import {modEq as M,coprime as Cop} from '../tools/graphs.mjs'
import {prime as Pr,divides as dvd} from '../tools/sequence.mjs'
import {msym,mtrans,changeM,sameMod} from '../tools/modular.mjs'
import {forward,reverse} from '../tools/divisibility.mjs'
import {injective,inj} from '../tools/finite.mjs'
const [mod,roots,stride,newRoots,newStride,P0,Q0,Qv,L0,xx,rr,ix,jx,cv]=vars('mod roots stride newRoots newStride P0 Q0 Qv L0 xx rr ix jx cv');
const root=(A,B,mod,n,x)=>{const v0=v('value');return ex(v0,and(H(A,B,x,s(n),v0),M(mod,v0,0)))};
const RootVals=(A,B,mod,n)=>(i,x)=>and(lt(x,mod),root(A,B,mod,n,x));
const RV=(A,B,mod,n,roots,stride,len)=>valid(RootVals(A,B,mod,n),roots,stride,len);
const lead=(A,B,mod)=>{const c=v('leading');return ex(c,and(entry(A,B,0,c),neg(M(mod,c,0))))};
const RootBound=(n)=>{const [A,B,mod,roots,stride]=vars('coef stride prime roots stride');return every([A,B,mod,roots,stride],impl(Pr(mod),lead(A,B,mod),injective(roots,stride,s(n)),RV(A,B,mod,n,roots,stride,s(n)),'bot'))};
const rootRead=(A,B,mod,n,roots,stride,len,i,x,body,proof='hyp')=>unpack([lt(x,mod),root(A,B,mod,n,x)],readValid(RootVals(A,B,mod,n),roots,stride,len,i,x,proof,'hyp'),body);
const rootOpen=(A,B,mod,n,x,z,body)=>obtain(z,and(H(A,B,x,s(n),z),M(mod,z,0)),'hyp',unpack([H(A,B,x,s(n),z),M(mod,z,0)],'hyp',body));
const leadOpen=(A,B,mod,c,body)=>obtain(c,and(entry(A,B,0,c),neg(M(mod,c,0))),'hyp',unpack([entry(A,B,0,c),neg(M(mod,c,0))],'hyp',body));
const rootConst=(A,B,x,z,c)=>hEq(A,B,x,1,z,c,'hyp',
  change(t=>H(A,B,x,1,t),step(x,0,c),c,'ring',apply('horner_step',[A,B,x,0,0,c],[use('horner_start',A,B,x),'hyp'])));
const noRoot0=gens([A,B,mod,roots,stride],intros(4,leadOpen(A,B,mod,c,
  obtain(x,entry(roots,stride,0,x),readEntry(roots,stride,0),rootRead(A,B,mod,0,roots,stride,1,0,x,
    rootOpen(A,B,mod,0,x,z,mp(M(mod,c,0),'hyp',change(t=>M(mod,t,0),z,c,rootConst(A,B,x,z,c),'hyp'))),posSucc(0))))));
const qLead=obtain(d,entry(C,D,0,d),readEntry(C,D,0),witness(d,both('hyp',change(t=>neg(M(mod,t,0)),c,d,sym(hEq(A,B,rr,1,d,c,
  readValid(coefs(A,B,rr),C,D,s(n),0,d,posSucc(n),'hyp'),
  change(t=>H(A,B,rr,1,t),step(rr,0,c),c,'ring',apply('horner_step',[A,B,rr,0,0,c],[use('horner_start',A,B,rr),'hyp'])))),'hyp'))));
const synAt=(A,B,rr,C,D,xx,n,P0,Q0,Qv)=>{const [k,p,q,z]=vars('len p q z');return invoke([p,q,z],[H(A,B,xx,s(n),p),H(A,B,rr,s(n),q),H(C,D,xx,n,z)],eq(add(p,mul(rr,z)),add(q,mul(xx,z))),
[P0,Q0,Qv],['hyp','hyp','hyp'],mp(CP(A,B,rr,C,D,n),spec(k,synGoal(A,B,rr,C,D,xx,k),n,use('horner_synthetic_identity',A,B,rr,C,D,xx))))};
const noMcp=(mod,z)=>reverse(Cop(mod,z),neg(dvd(mod,z)),apply('nat_prime_coprime_iff_not_dvd',[mod,z]),intro(mp(M(mod,z,0),'hyp',apply('dvd_mod_eq_zero_nat',[mod,z]))));
const modCancel=(mod,rr,xx,Qv,P0,Q0)=>apply('nat_mod_eq_add_left_cancel',[mod,P0,Q0,mul(rr,Qv),mul(xx,Qv)],[
  mtrans(mod,P0,0,Q0,'hyp',msym(mod,Q0,0)),sameMod(mod,add(P0,mul(rr,Qv)),add(Q0,mul(xx,Qv)),'hyp')]);
const rootQ=(mod,rr,xx,Qv,P0,Q0)=>['dne',intro(mp(eq(rr,xx),'hyp',apply('nat_mod_eq_eq_of_lt_of_lt',[mod,rr,xx],[
  changeM(mod,rr,xx,rr,xx,apply('mod_eq_cancel_coprime',[mod,rr,xx,Qv],[noMcp(mod,Qv),changeM(mod,mul(Qv,rr),mul(Qv,xx),mul(rr,Qv),mul(xx,Qv),modCancel(mod,rr,xx,Qv,P0,Q0),'ring','ring')]),'ring','ring'),'hyp','hyp'])))];
const rootQuot=readH(C,D,xx,s(n),Qv,have(eq(add(P0,mul(rr,Qv)),add(Q0,mul(xx,Qv))),synAt(A,B,rr,C,D,xx,s(n),P0,Q0,Qv),witness(Qv,both('hyp',rootQ(mod,rr,xx,Qv,P0,Q0)))));
console.log('root quotient');lemma('horner_root_quotient',[A,B,C,D,mod,n,rr,xx],[Pr(mod),lt(rr,mod),lt(xx,mod),neg(eq(rr,xx)),CP(A,B,rr,C,D,s(n)),root(A,B,mod,s(n),rr),root(A,B,mod,s(n),xx)],root(C,D,mod,n,xx),
  rootOpen(A,B,mod,s(n),rr,Q0,rootOpen(A,B,mod,s(n),xx,P0,rootQuot)));

const tailRel=(i,x)=>entry(roots,stride,s(i),x);
tabulate('horner_root_tail',[roots,stride],tailRel);
const tailTotal=gen(i,intro(obtain(x,tailRel(i,x),readEntry(roots,stride,s(i)),witness(x,'hyp'))));
const tailV=valid(tailRel,newRoots,newStride,s(n));
const tailRead=(i,x,p,q)=>readValid(tailRel,newRoots,newStride,s(n),i,x,p,q);
const tailInjProof=gens([ix,jx,xx],intros(4,mp(eq(s(ix),s(jx)),['inj',ix,jx],inj(roots,stride,s(s(n)),s(ix),s(jx),xx,succLe(s(ix),s(n),'hyp'),succLe(s(jx),s(n),'hyp'),tailRead(ix,xx,'hyp','hyp'),tailRead(jx,xx,'hyp','hyp')))));
const distinctRoot=intro(mp(eq(0,s(ix)),ne(0,s(ix),posSucc(ix)),inj(roots,stride,s(s(n)),0,s(ix),rr,posSucc(s(n)),succLe(s(ix),s(n),'hyp'),'hyp',change(t=>entry(roots,stride,s(ix),t),xx,rr,sym(),tailRead(ix,xx,'hyp','hyp')))));
const tailRoots=gens([ix,xx],intros(2,have(entry(roots,stride,s(ix),xx),tailRead(ix,xx,'hyp','hyp'),rootRead(A,B,mod,s(n),roots,stride,s(s(n)),s(ix),xx,
  both('hyp',apply('horner_root_quotient',[A,B,C,D,mod,n,rr,xx],['hyp','hyp','hyp',distinctRoot,'hyp','hyp','hyp'])),succLe(s(ix),s(n),'hyp')))));
const [ai,bi,pi,ri,si]=vars('ihA ihB ihP ihRoots ihStride');const inductionUse=invoke([ai,bi,pi,ri,si],[Pr(pi),lead(ai,bi,pi),injective(ri,si,s(n)),RV(ai,bi,pi,n,ri,si,s(n))],'bot',
  [C,D,mod,newRoots,newStride],['hyp','hyp',tailInjProof,tailRoots]);
const stepRoot=gens([A,B,mod,roots,stride],intros(4,
  leadOpen(A,B,mod,c,obtain(rr,entry(roots,stride,0,rr),readEntry(roots,stride,0),
  rootRead(A,B,mod,s(n),roots,stride,s(s(n)),0,rr,
    obtainAll([C,D],CP(A,B,rr,C,D,s(n)),apply('horner_synthetic_total',[A,B,rr,s(n)]),
      have(lead(C,D,mod),qLead,obtainAll([newRoots,newStride],tailV,tabulated('horner_root_tail',[roots,stride],tailRel,s(n),tailTotal),inductionUse))),posSucc(s(n)))))));
console.log('root bound');lemma('scope_polynomial_root_bound',[],[],all(n,RootBound(n)),induct(n,noRoot0,stepRoot));
import {power as Pow} from '../tools/graphs.mjs'
import {readPower,samePower} from '../tools/recursion.mjs'
import {stepPower,zeroPower,peelPower} from '../tools/power.mjs'
import {prev} from '../tools/order.mjs'
const [K,N0,F0,U0,V0,expo]=vars('degree predecessor coeff Pval Xval expo');
const coeffRules=(m,K)=>(i,c)=>conj(imp(eq(i,0),eq(c,1)),imp(eq(i,K),eq(c,m)),impl(neg(eq(i,0)),neg(eq(i,K)),eq(c,0)));
const cvRules=(m,K,A,B,N0)=>valid(coeffRules(m,K),A,B,N0);
const coeffCase1=witness(1,pack(intro('rfl'),intro(absurd(mp(eq(0,K),ne(0,K,'hyp'),via(i,sym(),'hyp')))),intros(2,absurd(mp(eq(i,0),'hyp')))));
const coeffCaseK=witness(mod,pack(intro(absurd(mp(eq(i,0),'hyp'))),intro('rfl'),intros(2,absurd(mp(eq(i,K),'hyp')))));
const coeffCase0=witness(0,pack(intro(absurd(mp(eq(i,0),'hyp'))),intro(absurd(mp(eq(i,K),'hyp'))),intros(2,'rfl')));
const coefficientWitness=gen(i,intro(cases(ex(c,coeffRules(mod,K)(i,c)),eq(i,0),coeffCase1,cases(ex(c,coeffRules(mod,K)(i,c)),eq(i,K),coeffCaseK,coeffCase0))));
tabulate('root_unity_coeff',[mod,K],coeffRules(mod,K));
lemma('root_unity_coeff_total',[mod,K],[lt(0,K)],exists([A,B],cvRules(mod,K,A,B,s(K))),tabulated('root_unity_coeff',[mod,K],coeffRules(mod,K),s(K),coefficientWitness));
const coeffRead=(mod,K,A,B,i,c,h)=>readValid(coeffRules(mod,K),A,B,s(K),i,c,h,'hyp');
const firstCoeff=(mod,K,A,B,c)=>mp(eq(0,0),left(conj(imp(eq(0,K),eq(c,mod)),impl(neg(eq(0,0)),neg(eq(0,K)),eq(c,0))),coeffRead(mod,K,A,B,0,c,posSucc(K))),'rfl');
const lastCoeff=(mod,K,A,B,c)=>mp(eq(K,K),left(impl(neg(eq(K,0)),neg(eq(K,K)),eq(c,0)),right(imp(eq(K,0),eq(c,1)),coeffRead(mod,K,A,B,K,c,refl(s(K))))),'rfl');
const zeroCoeff=(mod,K,A,B,i,c,h,nz,neK)=>mp(neg(eq(i,K)),mp(neg(eq(i,0)),right(imp(eq(i,K),eq(c,mod)),right(imp(eq(i,0),eq(c,1)),coeffRead(mod,K,A,B,i,c,h))),nz),neK);
const MonoPrefix=(A,B,x,K,i)=>{const z=v('prefix');return all(z,impl(lt(i,K),Pow(x,i,z),H(A,B,x,s(i),z)))};
const hornerAt1=change(t=>H(A,B,x,1,t),step(x,0,c),1,via(c,'ring',firstCoeff(mod,K,A,B,c)),apply('horner_step',[A,B,x,0,0,c],[use('horner_start',A,B,x),'hyp']));
const prefixBase=gen(z,intros(2,obtain(c,entry(A,B,0,c),readEntry(A,B,0),change(t=>H(A,B,x,1,t),1,z,sym(zeroPower(x,z)),hornerAt1))));
const z0=v('previous value');const prefixPrev=(u)=>invoke([z0],[lt(n,K),Pow(x,n,z0)],H(A,B,x,s(n),z0),[u],[ltLe(n,s(n),K,refl(s(n)),weaken(s(n),K,'hyp')),'hyp']);
const coeffZero=zeroCoeff(mod,K,A,B,s(n),c,ltLe(s(n),K,s(K),'hyp',weaken(K,s(K),refl(s(K)))),intro(mp(eq(0,s(n)),ne(0,s(n),posSucc(n)),sym())),ne(s(n),K,'hyp'));
const prefixStep=gen(z,intros(2,peelPower(x,n,z,u,obtain(c,entry(A,B,s(n),c),readEntry(A,B,s(n)),
 change(t=>H(A,B,x,s(s(n)),t),step(x,u,c),z,via(mul(u,x),rw(c,0,coeffZero),sym()),apply('horner_step',[A,B,x,s(n),u,c],[prefixPrev(u),'hyp']))))));
console.log('monomial prefix');lemma('root_unity_prefix',[mod,K,A,B,x],[cvRules(mod,K,A,B,s(K))],all(n,MonoPrefix(A,B,x,K,n)),induct(n,prefixBase,prefixStep));
const prefixAt=(mod,K,A,B,x,i,z,h,p)=>{const [j,w]=vars('exp value');return invoke([w],[lt(i,K),Pow(x,i,w)],H(A,B,x,s(i),w),[z],[h,p],spec(j,MonoPrefix(A,B,x,K,j),i,apply('root_unity_prefix',[mod,K,A,B,x])))};
const pNz=intro(mp(eq(0,K),ne(0,K,'hyp'),sym()));
const evalLeaf=change(t=>H(A,B,x,s(K),t),step(x,u,c),add(z,mod),via(add(mul(u,x),mod),rw(c,mod,lastCoeff(mod,K,A,B,c)),rw(z,mul(u,x),'hyp')),apply('horner_step',[A,B,x,K,u,c],[change(t=>H(A,B,x,t,u),s(n),K,sym(),prefixAt(mod,K,A,B,x,n,u,change(t=>lt(n,t),s(n),K,sym(),refl(s(n))),'hyp')),'hyp']));
const evalStep=obtain(n,eq(K,s(n)),prev(K,pNz),have(Pow(x,s(n),z),change(t=>Pow(x,t,z),K,s(n),'hyp','hyp'),peelPower(x,n,z,u,obtain(c,entry(A,B,K,c),readEntry(A,B,K),evalLeaf))));
console.log('monomial evaluation');lemma('root_unity_eval',[mod,K,A,B,x,z],[lt(0,K),cvRules(mod,K,A,B,s(K)),Pow(x,K,z)],H(A,B,x,s(K),add(z,mod)),evalStep);
const AllUnity=(p,K)=>{const [x,z]=vars('base result');return every([x,z],impl(lt(0,x),lt(x,p),Pow(x,K,z),M(p,z,1)))};
const counterExists=(p,K)=>{const [x,z]=vars('base result');return exists([x,z],conj(lt(0,x),lt(x,p),Pow(x,K,z),neg(M(p,z,1))))};
const rootRow=(i,x)=>eq(x,s(i));tabulate('root_unity_indices',[],rootRow);
const rootRows=valid(rootRow,roots,stride,s(K));
const rowRead=(i,x,h)=>readValid(rootRow,roots,stride,s(K),i,x,h,'hyp');
const indexInj=gens([ix,jx,xx],intros(4,mp(eq(s(ix),s(jx)),['inj',ix,jx],via(xx,sym(rowRead(ix,xx,'hyp')),rowRead(jx,xx,'hyp')))));
const rootSmall=(i,x)=>change(t=>lt(t,s(mod)),s(i),x,sym(rowRead(i,x,'hyp')),leLt(s(i),s(K),s(mod),'hyp',succLe(s(K),mod,'hyp')));
const allGet=invoke([i,w],[lt(0,i),lt(i,s(mod)),Pow(i,K,w)],M(s(mod),w,1),[xx,z]);
const modRoot=mtrans(s(mod),add(z,mod),add(1,mod),0,apply('nat_mod_eq_add_right',[s(mod),z,1,mod],[allGet]),witnesses([0,1],'ring'));
const rootLeaf=readPower(xx,K,z,witness(add(z,mod),both(apply('root_unity_eval',[mod,K,A,B,xx,z]),modRoot)));
const rowRoot=gens([ix,xx],intros(2,have(eq(xx,s(ix)),rowRead(ix,xx,'hyp'),have(lt(0,xx),change(t=>lt(0,t),s(ix),xx,sym(),posSucc(ix)),have(lt(xx,s(mod)),rootSmall(ix,xx),both('hyp',rootLeaf))))));
const leadingUnity=obtain(c,entry(A,B,0,c),readEntry(A,B,0),witness(c,both('hyp',intro(mp(dvd(s(mod),1),apply('nat_prime_not_dvd_one',[s(mod)]),apply('mod_eq_zero_dvd',[s(mod),1],[change(t=>M(s(mod),t,0),c,1,firstCoeff(mod,K,A,B,c),'hyp')]))))));
const rootUnityBad=invoke([ai,bi,pi,ri,si],[Pr(pi),lead(ai,bi,pi),injective(ri,si,s(K)),RV(ai,bi,pi,K,ri,si,s(K))],'bot',
[A,B,s(mod),roots,stride],['hyp',leadingUnity,indexInj,rowRoot],spec(n,RootBound(n),K,use('scope_polynomial_root_bound')));
const allContr=obtainAll([A,B],cvRules(mod,K,A,B,s(K)),apply('root_unity_coeff_total',[mod,K]),obtainAll([roots,stride],rootRows,
 tabulated('root_unity_indices',[],rootRow,s(K),gen(i,intro(witness(s(i),'rfl')))),rootUnityBad));
console.log('root unity proper');lemma('root_unity_not_all',[mod,K],[Pr(s(mod)),lt(0,K),lt(K,mod),AllUnity(s(mod),K)],'bot',allContr);
const badAll=gens([x,z],intros(3,['dne',intro(mp(counterExists(s(mod),K),'hyp',witnesses([x,z],pack('hyp','hyp','hyp','hyp'))))]));
lemma('scope_prime_root_of_unity_not_all',[mod,K],[Pr(s(mod)),lt(0,K),lt(K,mod)],counterExists(s(mod),K),['dne',intro(apply('root_unity_not_all',[mod,K],['hyp','hyp','hyp',badAll]))]);

export {counterExists};
