import '../tools/proofs.mjs'
import {vars,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr,request,pack} from '../tools/calculus.mjs'
import {zero,strict,conflict,ne,posSucc,change,trans,leLt,ltLe,weaken} from '../tools/order.mjs'
import {power as P,modEq as M,coprime as C,remainder as R} from '../tools/graphs.mjs'
import {either,divides as dvd} from '../tools/sequence.mjs'
import {msym,mtrans,changeM,sameMod} from '../tools/modular.mjs'
import {zeroPower,peelPower,onePower,stepPower} from '../tools/power.mjs'
import {commonOne,selfDvd} from '../tools/euclid.mjs'
import {cancelCoprime,gcdOne} from '../tools/scaling.mjs'
import {readR,remBound,sameRemainder} from '../tools/mod-order.mjs'
import {powPos} from '../tools/fact.mjs'
import {samePower} from '../tools/recursion.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
const [x,y,g,h,k,z,a,b,u,v,e,p,q]=vars('x y g h k z a b u v e p q');
const fixLt=(a,b)=>witness(b-a-1,'ring');const neq=(a,b)=>a<b?ne(a,b,fixLt(a,b)):intro(mp(eq(b,a),ne(b,a,fixLt(b,a)),sym()));
const mod=(m,a,b)=>{if((a-b)%m!==0)throw Error('bad numeric mod');const t=(a-b)/m;return witnesses(t>=0?[0,t]:[-t,0],'ring')};
const modDistinct=(m,a,b,h)=>mp(eq(a,b),neq(a,b),apply('nat_mod_eq_eq_of_lt_of_lt',[m,a,b],[h,fixLt(a,m),fixLt(b,m)]));
const U=(m,x,y)=>conj(lt(x,m),lt(y,m),M(m,mul(x,y),1));const ux=(m,x,y,p)=>left(conj(lt(y,m),M(m,mul(x,y),1)),p),uy=(m,x,y,p)=>left(M(m,mul(x,y),1),right(lt(x,m),p)),um=(m,x,y,p)=>right(lt(y,m),right(lt(x,m),p));
function finite(goal,x,m,leaf,lower=zero(x),k=0){if(k===m)return absurd(conflict(x,m,'hyp',lower));const no=have(le(k+1,x),strict(k,x,lower,intro(mp(eq(x,k),'hyp',sym()))),finite(goal,x,m,leaf,'hyp',k+1));return cases(goal,eq(x,k),leaf(k),no)}
const unitFixed=(m,x)=>pack(fixLt(x,m),fixLt(x,m),mod(m,x*x,1));
const badEven=(m,x,y,k)=>{const h0=um(m,x,y,'hyp'),h1=change(t=>M(m,mul(t,y),1),x,k,'hyp',h0),h2=apply('nat_mod_eq_of_dvd',[2,m,mul(k,y),1],[witness(m/2,'ring'),h1]),h3=apply('dvd_mod_eq_zero_nat',[2,mul(k,y)],[witness(mul(k/2,y),'ring')]);return absurd(modDistinct(2,0,1,mtrans(2,0,mul(k,y),1,msym(2,mul(k,y),0,h3),h2)))};
const posGoal=(m,g,x)=>exists([e,z],conj(lt(e,2),P(g,e,z),M(m,z,x)));
function fixedCyclic(m,gen){const existsGoal=posGoal(m,gen,x);const leaves=k=>{if(m>1&&k%2===0)return badEven(m,x,y,k);const ee=m===1||k===1?0:1,zz=ee===0?1:gen;return rw(x,k,'hyp',witnesses([ee,zz],pack(fixLt(ee,2),ee===0?use('power_start',gen):onePower(gen),mod(m,zz,k))))};const q=have(lt(x,m),ux(m,x,y,'hyp'),finite(existsGoal,x,m,leaves));const full=and(U(m,gen,gen),every([x,y],imp(U(m,x,y),existsGoal)));lemma('cata_cyclic_fixed_'+m,[],[],full,both(unitFixed(m,gen),gens([x,y],intro(q))))}
fixedCyclic(1,0);fixedCyclic(2,1);fixedCyclic(4,3);
const sqGoal=M(8,mul(g,g),1);lemma('cata_unit8_square',[g,h],[U(8,g,h)],sqGoal,have(lt(g,8),ux(8,g,h,'hyp'),finite(sqGoal,g,8,k=>k%2===0?badEven(8,g,h,k):rw(g,k,'hyp',mod(8,k*k,1)))));
const classM=z=>either(M(8,z,1),M(8,z,g));const baseClass=gen(z,intro(intro(absurd(mp(M(8,z,1),'hyp',sameMod(8,z,1,zeroPower(g,z)))))));const prevClass=invoke([p],[P(g,k,p)],classM(p),[u]);const product1=changeM(8,z,g,mul(u,g),mul(1,g),apply('nat_mod_eq_mul_right',[8,u,1,g],['hyp']),sym(),'ring');const productG=changeM(8,z,1,mul(u,g),1,mtrans(8,mul(u,g),mul(g,g),1,apply('nat_mod_eq_mul_right',[8,u,g,g],[mp(neg(M(8,u,1)),prevClass)]),apply('cata_unit8_square',[g,h])),sym(),'ring');const stepClass=gen(z,intro(peelPower(g,k,z,u,cases(classM(z),M(8,u,1),intro(product1),intro(absurd(mp(M(8,z,1),'hyp',productG)))))));lemma('cata_unit8_power_class',[g,h],[U(8,g,h)],every([k,z],imp(P(g,k,z),classM(z))),induct(k,baseClass,stepClass));
const swapUnit=pack(uy(8,g,h),ux(8,g,h),change(t=>M(8,t,1),mul(g,h),mul(h,g),'ring',um(8,g,h)));
const distinctGoal=(x)=>conj(U(8,x,x),neg(eq(x,1)),neg(eq(x,g)),neg(eq(x,h)));
const chose=(x,ng,nh)=>witness(x,pack(unitFixed(8,x),neq(x,1),ng,nh));const distinct=ex(x,distinctGoal(x));
const ngEq=(x,k,g)=>intro(mp(eq(x,k),neq(x,k),change(t=>eq(x,t),g,k,'hyp','hyp')));
const ngNot=(x,g)=>intro(mp(eq(g,x),'hyp',sym()));
const choice=cases(distinct,eq(g,3),cases(distinct,eq(h,5),chose(7,ngEq(7,3,g),ngEq(7,5,h)),chose(5,ngEq(5,3,g),ngNot(5,h))),cases(distinct,eq(h,3),cases(distinct,eq(g,5),chose(7,ngEq(7,5,g),ngEq(7,3,h)),chose(5,ngNot(5,g),ngEq(5,3,h))),chose(3,ngNot(3,g),ngNot(3,h))));
lemma('cata_unit8_choose',[g,h],[],distinct,choice);
const target=exists([x],and(U(8,x,x),every([k,z],and(imp(P(g,k,z),neg(M(8,z,x))),imp(P(h,k,z),neg(M(8,z,x)))))));
const noFrom=(base,inv,baseLt,baseNe,pow)=>{const Class=either(M(8,z,1),M(8,z,base)),pw=invoke([p,q],[P(base,p,q)],either(M(8,q,1),M(8,q,base)),[k,z],[pow],apply('cata_unit8_power_class',[base,inv],[base===g?'hyp':swapUnit]));const clash=(a,neqProof,la,modProof)=>mp(eq(x,a),neqProof,apply('nat_mod_eq_eq_of_lt_of_lt',[8,x,a],[mtrans(8,x,z,a,msym(8,z,x,'hyp'),modProof),ux(8,x,x,'hyp'),la]));const answer=cases(neg(M(8,z,x)),M(8,z,1),intro(clash(1,'hyp',fixLt(1,8),'hyp')),intro(clash(base,baseNe,baseLt,mp(neg(M(8,z,1)),pw))));return answer};
// Use actual signed exponent base either unit or inverse; no implicit positive-only restriction.
const noG=noFrom(g,h,ux(8,g,h,'hyp'),'hyp','hyp'),noH=noFrom(h,g,uy(8,g,h,'hyp'),'hyp','hyp');
lemma('cata_unit8_not_cyclic',[g,h],[U(8,g,h)],target,obtain(x,distinctGoal(x),use('cata_unit8_choose',g,h),unpack([U(8,x,x),neg(eq(x,1)),neg(eq(x,g)),neg(eq(x,h))],'hyp',witness(x,both('hyp',gens([k,z],both(intro(noG),intro(noH))))))));
const full=conj(...[1,2,4].map(m=>{const gen=m===4?3:m===2?1:0;return and(U(m,gen,gen),every([x,y],imp(U(m,x,y),posGoal(m,gen,x))))}),every([g,h],imp(U(8,g,h),target)));lemma('scope_zmod_fixed_unit_cyclicity',[],[],full,pack(use('cata_cyclic_fixed_1'),use('cata_cyclic_fixed_2'),use('cata_cyclic_fixed_4'),gens([g,h],intro(apply('cata_unit8_not_cyclic',[g,h])))));
const [m,n,r,t,w,d,f,j]=vars('m n r t w d f j');
const CP=(x,n)=>all(w,imp(P(2,n,w),C(x,w)));
const baseCP=gen(w,intro(gen(d,intros(2,apply('dvd_one',[d],[change(q=>dvd(d,q),w,1,zeroPower(2,w),'hyp')])))));
const cpIH=invoke([f],[P(2,n,f)],C(x,f),[u]);
const stepCP=gen(w,intro(peelPower(2,n,w,u,have(C(x,u),cpIH,gen(d,intros(2,commonOne(x,u,d,'hyp',
  cancelCoprime(d,u,2,change(q=>dvd(d,q),w,mul(u,2),'hyp','hyp'),apply('nat_coprime_of_dvd_left',[d,x,2])))))))));
lemma('cata_coprime_two_power',[x],[C(x,2)],all(n,CP(x,n)),induct(n,baseCP,stepCP));
const pow2=change(t=>P(2,2,t),mul(2,2),4,'ring',apply('power_at_two',[2]));const pow3=change(t=>P(2,3,t),mul(4,2),8,'ring',stepPower(2,2,4,pow2));
const mBound=apply('power_mono_exponent',[2,3,n,8,m],[fixLt(0,2),'hyp',pow3,'hyp']);
const mDiv=apply('power_dvd_of_le',[2,3,n,8,m],['hyp',pow3,'hyp']);
const reduced8=(a,b,h)=>apply('nat_mod_eq_of_dvd',[8,m,a,b],[mDiv,h]);
const modR=(a,r)=>sameRemainder(a,8,r);
const reducedUnit=(g,h,r,t)=>pack(remBound(g,8,r,fixLt(0,8)),remBound(h,8,t,fixLt(0,8)),mtrans(8,mul(r,t),mul(g,h),1,apply('nat_mod_eq_mul',[8,r,g,t,h],[modR(g,r),modR(h,t)]),reduced8(mul(g,h),1,um(m,g,h,'hyp'))));
const sqFrom=(g,h,r,t)=>mtrans(8,mul(g,g),mul(r,r),1,apply('nat_mod_eq_mul',[8,g,r,g,r],[msym(8,r,g,modR(g,r)),msym(8,r,g,modR(g,r))]),apply('cata_unit8_square',[r,t]));
const arbitrarySquare=M(8,mul(g,g),1);
const stepClassUnbounded=gen(z,intro(peelPower(g,k,z,u,cases(classM(z),M(8,u,1),intro(product1),intro(absurd(mp(M(8,z,1),'hyp',
  changeM(8,z,1,mul(u,g),1,mtrans(8,mul(u,g),mul(g,g),1,apply('nat_mod_eq_mul_right',[8,u,g,g],[mp(neg(M(8,u,1)),prevClass)]),'hyp'),sym(),'ring'))))))));
lemma('cata_unit8_power_class_general',[g],[arbitrarySquare],every([k,z],imp(P(g,k,z),classM(z))),induct(k,baseClass,stepClassUnbounded));
const noPower=(a,res,inv,neX,ha)=>{const cls=invoke([p,q],[P(a,p,q)],either(M(8,q,1),M(8,q,a)),[k,z],['hyp'],apply('cata_unit8_power_class_general',[a],[ha]));
  const target8=reduced8(z,x,'hyp');
  const xLt=ux(8,x,x,'hyp');
  const C1=mp(eq(x,1),'hyp',apply('nat_mod_eq_eq_of_lt_of_lt',[8,x,1],[mtrans(8,x,z,1,msym(8,z,x,target8),'hyp'),xLt,fixLt(1,8)]));
  const Cres=mp(eq(x,res),neX,apply('nat_mod_eq_eq_of_lt_of_lt',[8,x,res],[mtrans(8,x,z,res,msym(8,z,x,target8),mtrans(8,z,a,res,mp(neg(M(8,z,1)),cls),msym(8,res,a,modR(a,res)))),xLt,remBound(a,8,res,fixLt(0,8))]));
  return intro(cases('bot',M(8,z,1),C1,Cres));
};
const result=(m,g,h)=>exists([x,y],and(U(m,x,y),every([k,z],and(imp(P(g,k,z),neg(M(m,z,x))),imp(P(h,k,z),neg(M(m,z,x)))))));
const mBig=ltLe(1,8,m,fixLt(1,8),mBound);
const xSmall=ltLe(x,8,m,ux(8,x,x,'hyp'),mBound);
const xC2=apply('nat_coprime_of_mul_mod_eq_one',[x,x,2],[apply('nat_mod_eq_of_dvd',[2,8,mul(x,x),1],[witness(4,'ring'),um(8,x,x,'hyp')])]);
const xCReal=invoke([f],[P(2,n,f)],C(x,f),[m],['hyp'],spec(j,CP(x,j),n,apply('cata_coprime_two_power',[x],[xC2])));
const invProof=apply('solve_linear_congruence',[x,m,1,1],[gcdOne(x,m,xCReal),selfDvd(1),weaken(1,m,mBig)]);
const notg=noPower(g,r,t,'hyp',sqFrom(g,h,r,t));
const noth=noPower(h,t,r,'hyp',sqFrom(h,g,t,r));
const unitSynth=obtain(y,and(lt(y,m),M(m,mul(x,y),1)),invProof,unpack([lt(y,m),M(m,mul(x,y),1)],'hyp',
  witnesses([x,y],both(pack(xSmall,'hyp','hyp'),gens([k,z],both(intro(notg),intro(noth)))))));
const dst=conj(U(8,x,x),neg(eq(x,1)),neg(eq(x,r)),neg(eq(x,t)));
const generic=readR(g,8,r,readR(h,8,t,have(U(8,r,t),reducedUnit(g,h,r,t),have(U(8,t,r),pack(uy(8,r,t,'hyp'),ux(8,r,t,'hyp'),change(q=>M(8,q,1),mul(r,t),mul(t,r),'ring',um(8,r,t,'hyp'))),
  obtain(x,dst,use('cata_unit8_choose',r,t),unpack([U(8,x,x),neg(eq(x,1)),neg(eq(x,r)),neg(eq(x,t))],'hyp',unitSynth))))));
lemma('cata_units_two_pow_not_cyclic',[n,m,g,h],[le(3,n),P(2,n,m),U(m,g,h)],result(m,g,h),generic);
const proof=request(process.argv[3]||'cata_units_two_pow_not_cyclic'),task=['pa',proof[1],'?'];console.log('bytes',JSON.stringify(proof).length);if(process.env.DUMP){const fs=await import('node:fs');fs.writeFileSync(process.env.DUMP,JSON.stringify(proof));process.exit(0)}const worker=prover([]);try{const now=Date.now(),r=await worker.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log(JSON.stringify((r.trial.issues??[]).map(({reason,path,goal})=>({reason,path,goal}))).slice(0,5000));process.exitCode=1}else{saveResult(r,process.argv[2]);console.log('checked',Date.now()-now,'ms',r.evidence.verification.producerCommand)}}finally{await worker.close()}