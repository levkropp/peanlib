import '../../tools/proofs.mjs';
import {entries,vars,v as fresh,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,lemma,use,apply,both,left,right,intro,intros,gen,gens,mp,obtain,obtainAll,unpack,via,sym,congr,invoke,induct,spec,have,cases,witness,absurd} from '../../tools/calculus.mjs';
import {refl,zero,weaken,fromEq,strict,change,posSucc,ne,conflict,plus,posMul,times,ltLe,leLt,trans,eqLE,notLe,notLt,convert,succLe,prev} from '../../tools/order.mjs';
import {choose as C,modEq as M,power as Pow} from '../../tools/graphs.mjs';
import {readPower} from '../../tools/recursion.mjs';import {nextPower,zeroPower} from '../../tools/power.mjs';
import {readChoose,stepChoose} from '../../tools/pascal.mjs';import {sameChoose,firstChoose,lastChoose,outside} from '../../tools/choose.mjs';
import {sameMod,changeM,mtrans} from '../../tools/modular.mjs';import {pos} from '../../tools/divisibility.mjs';import {nonzero,primeNz} from '../../tools/prime.mjs';import {divides as dvd,prime as Pr} from '../../tools/sequence.mjs';
const [p,q,r,t,j,z,l,h,x,y,c,d,e,f,u,v,w,q1,r1,t1,j1,z1,l1,h1,i]=vars('lucP lucQ lucR lucT lucJ lucZ lucL lucH lucX lucY lucC lucD lucE lucF lucU lucV lucW lucQ1 lucR1 lucT1 lucJ1 lucZ1 lucL1 lucH1 lucI');
const idx=(q,r)=>add(mul(p,q),r);const A=(q,r,t,j,z,l,h)=>[lt(r,p),lt(j,p),C(idx(q,r),idx(t,j),z),C(r,j,l),C(q,t,h)];
const goal=(q,r,t,j,z,l,h)=>M(p,z,mul(l,h));const run=(q,r,t,j,z,l,h)=>invoke([r1,t1,j1,z1,l1,h1],A(q,r1,t1,j1,z1,l1,h1),goal(q,r1,t1,j1,z1,l1,h1),[r,t,j,z,l,h]);
const phi=(q,r)=>{let [t,j,z,l,h]=vars("phiT phiJ phiZ phiL phiH");return every([t,j,z,l,h],impl(...A(q,r,t,j,z,l,h),goal(q,r,t,j,z,l,h)))};const allR=q=>{let [r]=vars("phiR");return all(r,phi(q,r))};
const moveC=(a,b,A,B,z,ea='ring',eb='ring',h='hyp')=>change(i=>C(A,i,z),b,B,eb,change(i=>C(i,b,z),a,A,ea,h));
const pc=(N,K,n,k,z,x,y,er='ring',ec='ring')=>stepChoose(n,k,z,x,y,moveC(N,K,s(n),s(k),z,er,ec), 'hyp',moveC(n,K,n,s(k),y,'ring',ec));
const addM=(a,b,c,d,pa,pb)=>apply('nat_mod_eq_add',[p,a,b,c,d],[pa,pb]);const roll=(a,b,c,d,proof,l,r)=>changeM(p,a,b,c,d,proof,l,r);const eqM=(a,b,e)=>sameMod(p,a,b,e);
const zeroCase=(Q,R)=>{const ze=firstChoose(idx(Q,R),z,moveC(idx(Q,R),idx(t,j),idx(Q,R),0,z,'ring',via(idx(0,0),congr(i,idx(i,j),t,0,'hyp'), 'ring')));return ze};
const idxT0=via(idx(0,j),congr(i,idx(i,j),t,0),'ring');
const upperFirst=firstChoose(0,h,moveC(0,t,0,0,h,'ring','hyp'));
const upperNormal=eqM(z,mul(l,h),via(l,sameChoose(r,j,z,l,moveC(idx(0,r),idx(t,j),r,j,z,'ring',idxT0),'hyp'),mul(l,1),'ring',congr(i,mul(l,i),1,h,sym(upperFirst))));
const pLe=convert(p,idx(t,j),add(mul(p,s(0)),0),add(mul(p,t),j),plus(mul(p,s(0)),mul(p,t),0,j,times(p,p,s(0),t,refl(p),pos(t)),zero(j)));
const z0=outside(idx(0,r),idx(t,j),z,convert(s(idx(0,r)),idx(t,j),s(r),idx(t,j),ltLe(r,p,idx(t,j),'hyp',pLe)));
const upperPositive=eqM(z,mul(l,h),via(0,z0,mul(l,0),'ring',congr(i,mul(l,i),0,h,sym(outside(0,t,h,pos(t))))));
const upperZero=cases(M(p,z,mul(l,h)),eq(t,0),upperNormal,upperPositive);
lemma('scope_lucas_upper_zero',[p,r,t,j,z,l,h],A(0,r,t,j,z,l,h),M(p,z,mul(l,h)),upperZero);
const read=(n,k,z,b)=>readChoose(n,k,z,b);
const scope=(q,r,t,j,z,l,h,pr,ps,body)=>body;
// All four positive-low/carry transition lemmas work over arbitrary indices and graph values.
// First transfer from the two previous coefficient residues plus exact Pascal equations.
lemma('scope_lucas_modular_pascal',[p,z,l,h,x,y,c,d,e,f],[eq(z,add(x,y)),eq(mul(l,h),add(mul(c,d),mul(e,f))),M(p,x,mul(c,d)),M(p,y,mul(e,f))],M(p,z,mul(l,h)),roll(z,mul(l,h),add(x,y),add(mul(c,d),mul(e,f)),addM(x,mul(c,d),y,mul(e,f),'hyp','hyp'),sym(),sym()));
const combine=(z,l,h,x,y,c,d,e,f,ze,pe,pa,pb)=>apply('scope_lucas_modular_pascal',[p,z,l,h,x,y,c,d,e,f],[ze,pe,pa,pb]);
const pEq=eq(p,s(u));const uLt=change(i=>lt(u,i),s(u),p,sym(),refl(s(u)));
const rLt=weaken(s(r),p);const vLt=weaken(s(v),p);
const first0=(N,K,z)=>firstChoose(N,z,moveC(N,K,N,0,z));
lemma('scope_lucas_zero_column',[p,q,r,z,l,h],[C(idx(q,r),idx(0,0),z),C(r,0,l),C(q,0,h)],M(p,z,mul(l,h)),eqM(z,mul(l,h),via(1,first0(idx(q,r),idx(0,0),z),mul(1,1),'ring',mul(l,1),congr(i,mul(i,1),1,l,sym(firstChoose(r,l))),congr(i,mul(l,i),1,h,sym(firstChoose(q,h))))));
const earlierLow=(Q,R,T,J,Z,L,H,pr,ps)=>invoke([t1,j1,z1,l1,h1],A(Q,R,t1,j1,z1,l1,h1),goal(Q,R,t1,j1,z1,l1,h1),[T,J,Z,L,H],[pr,ps,'hyp','hyp','hyp'],'hyp');
const earlierRow=(Q,R,T,J,Z,L,H,pr,ps)=>invoke([r1,t1,j1,z1,l1,h1],A(Q,r1,t1,j1,z1,l1,h1),goal(Q,r1,t1,j1,z1,l1,h1),[R,T,J,Z,L,H],[pr,ps,'hyp','hyp','hyp'],'hyp');
const qn=idx(q,r),kn=idx(t,v),K=idx(t,s(v));
const normalProduct=via(mul(add(c,e),h),congr(i,mul(i,h),l,add(c,e),stepChoose(r,v,l,c,e)),'ring');
const normal=read(qn,kn,x,read(qn,K,y,read(r,v,c,read(r,s(v),e,combine(z,l,h,x,y,c,h,e,h,pc(idx(q,s(r)),K,qn,kn,z,x,y),normalProduct,earlierLow(q,r,t,v,x,c,h,rLt,vLt),earlierLow(q,r,t,s(v),y,e,h,rLt,'hyp'))))));
lemma('scope_lucas_low_no_carry',[p,q,r,t,v,z,l,h],[phi(q,r),...A(q,s(r),t,s(v),z,l,h)],M(p,z,mul(l,h)),normal);
const carryColEq=via(add(mul(p,v),p),'ring',add(mul(p,v),s(u)),congr(i,add(mul(p,v),i),p,s(u)),'ring');
const rLtU=unsuccLocal=>apply('rp_succ_cancel',[s(r),u],[change(i=>lt(s(r),i),p,s(u),'hyp','hyp')]);
const lowOutside=outside(r,u,c,rLtU());const lowCarryProduct=via(mul(1,h),congr(i,mul(i,h),l,1,firstChoose(s(r),l)),h,'ring',add(mul(0,d),mul(1,h)),'ring',add(mul(c,d),mul(1,h)),congr(i,add(mul(i,d),mul(1,h)),0,c,sym(lowOutside)),congr(i,add(mul(c,d),mul(i,h)),1,e,sym(firstChoose(r,e))));
const normalCarry=obtain(u,pEq,prev(p,primeNz(p)),read(qn,idx(v,u),x,read(qn,idx(s(v),0),y,read(r,u,c,read(r,0,e,read(q,v,d,combine(z,l,h,x,y,c,d,e,h,pc(idx(q,s(r)),idx(s(v),0),qn,idx(v,u),z,x,y,'ring',carryColEq),lowCarryProduct,earlierLow(q,r,v,u,x,c,d,rLt,uLt),earlierLow(q,r,s(v),0,y,e,h,rLt,'hyp'))))))));
lemma('scope_lucas_low_col_carry',[p,q,r,v,z,l,h],[Pr(p),phi(q,r),...A(q,s(r),s(v),0,z,l,h)],M(p,z,mul(l,h)),normalCarry);
const carryRowEq=via(add(mul(p,q),p),'ring',add(mul(p,q),s(u)),congr(i,add(mul(p,q),i),p,s(u)),'ring');
const prevN=idx(q,u),nowN=idx(s(q),0);
const fEq=stepChoose(u,v,f,c,e,moveC(p,s(v),s(u),s(v),f,'hyp','ring'));
const primeDvd=invoke([z1],[C(p,s(v),z1)],dvd(p,z1),[f],['hyp'],apply('nat_prime_dvd_choose_self',[p,s(v)],['hyp',nonzero(s(v),posSucc(v)),'hyp']));
const mF=apply('dvd_mod_eq_zero_nat',[p,f],[primeDvd]);
const mFd=apply('nat_mod_eq_mul_right',[p,f,0,d],[mF]);
const fSum=via(mul(add(c,e),d),congr(i,mul(i,d),f,add(c,e),fEq),'ring');
const l0=outside(0,s(v),l,posSucc(v));
const zeroProduct=via(mul(0,h),'ring',congr(i,mul(i,h),0,l,sym(l0)));
const secondM=roll(add(mul(c,d),mul(e,d)),mul(l,h),mul(f,d),mul(0,d),mFd,fSum,zeroProduct);
const wrapLeft=obtain(u,pEq,prev(p,primeNz(p)),read(prevN,idx(t,v),x,read(prevN,idx(t,s(v)),y,read(u,v,c,read(u,s(v),e,read(q,t,d,read(p,s(v),f,
 mtrans(p,z,add(mul(c,d),mul(e,d)),mul(l,h),roll(z,add(mul(c,d),mul(e,d)),add(x,y),add(mul(c,d),mul(e,d)),addM(x,mul(c,d),y,mul(e,d),earlierRow(q,u,t,v,x,c,d,uLt,vLt),earlierRow(q,u,t,s(v),y,e,d,uLt,'hyp')),sym(pc(nowN,idx(t,s(v)),prevN,idx(t,v),z,x,y,carryRowEq)),'ring'),secondM))))))));
lemma('scope_lucas_row_carry',[p,q,t,v,z,l,h],[Pr(p),allR(q),...A(s(q),0,t,s(v),z,l,h)],M(p,z,mul(l,h)),wrapLeft);
const bothProduct=via(mul(1,h),congr(i,mul(i,h),l,1,firstChoose(0,l)),h,'ring',add(d,f),stepChoose(q,v,h,d,f),add(mul(1,d),mul(1,f)),'ring',add(mul(c,d),mul(1,f)),congr(i,add(mul(i,d),mul(1,f)),1,c,sym(lastChoose(u,c))),congr(i,add(mul(c,d),mul(i,f)),1,e,sym(firstChoose(u,e))));
const wrapBoth=obtain(u,pEq,prev(p,primeNz(p)),read(prevN,idx(v,u),x,read(prevN,idx(s(v),0),y,read(u,u,c,read(u,0,e,read(q,v,d,read(q,s(v),f,combine(z,l,h,x,y,c,d,e,f,pc(nowN,idx(s(v),0),prevN,idx(v,u),z,x,y,carryRowEq,carryColEq),bothProduct,earlierRow(q,u,v,u,x,c,d,uLt,uLt),earlierRow(q,u,s(v),0,y,e,f,uLt,'hyp')))))))));
lemma('scope_lucas_double_carry',[p,q,v,z,l,h],[Pr(p),allR(q),...A(s(q),0,s(v),0,z,l,h)],M(p,z,mul(l,h)),wrapBoth);
const dispatch=(Q,R,normalName,carryName,normalArgs,carryArgs,normalPrior,carryPrior)=>{
 const K=idx(t,j);const col0=congr(i,idx(t,i),j,0);const colS=congr(i,idx(t,i),j,s(v));
 const both0=via(idx(0,j),congr(i,idx(i,j),t,0),congr(i,idx(0,i),j,0));
 const tS=via(idx(s(v),j),congr(i,idx(i,j),t,s(v)),congr(i,idx(s(v),i),j,0));
 const eqJ0=C(R,0,l),eqJS=C(R,s(v),l),eqT0=C(Q,0,h),eqTS=C(Q,s(v),h);
 const rJ0=change(i=>lt(i,p),j,0,'hyp','hyp'),rJS=change(i=>lt(i,p),j,s(v),'hyp','hyp');
 const bothZero=apply('scope_lucas_zero_column',[p,Q,R,z,l,h],[moveC(idx(Q,R),K,idx(Q,R),idx(0,0),z,'ring',both0),moveC(R,j,R,0,l,'ring','hyp'),moveC(Q,t,Q,0,h,'ring','hyp')]);
 const carry=obtain(v,eq(t,s(v)),prev(t),apply(carryName,[p,...carryArgs,v,z,l,h],[...carryPrior,'hyp',rJ0,moveC(idx(Q,R),K,idx(Q,R),idx(s(v),0),z,'ring',tS),moveC(R,j,R,0,l,'ring','hyp'),moveC(Q,t,Q,s(v),h,'ring','hyp')]));
 const noCarry=obtain(v,eq(j,s(v)),prev(j),apply(normalName,[p,...normalArgs,t,v,z,l,h],[...normalPrior,'hyp',rJS,moveC(idx(Q,R),K,idx(Q,R),idx(t,s(v)),z,'ring',colS),moveC(R,j,R,s(v),l,'ring','hyp'),'hyp']));
 return gens([t,j,z,l,h],intros(5,cases(M(p,z,mul(l,h)),eq(j,0),cases(M(p,z,mul(l,h)),eq(t,0),bothZero,carry),noCarry)));
};
lemma('scope_lucas_low_step',[p,q,r],[Pr(p),phi(q,r)],phi(q,s(r)),dispatch(q,s(r),'scope_lucas_low_no_carry','scope_lucas_low_col_carry',[q,r],[q,r],['hyp'],['hyp','hyp']));
lemma('scope_lucas_wrap_step',[p,q],[Pr(p),allR(q)],phi(s(q),0),dispatch(s(q),0,'scope_lucas_row_carry','scope_lucas_double_carry',[q],[q],['hyp','hyp'],['hyp','hyp']));
const baseQ=gen(r,gens([t,j,z,l,h],intros(5,apply('scope_lucas_upper_zero',[p,r,t,j,z,l,h]))));
const advanceQ=induct(r,apply('scope_lucas_wrap_step',[p,q]),apply('scope_lucas_low_step',[p,s(q),r]));
lemma('scope_lucas_all',[p],[Pr(p)],all(q,allR(q)),induct(q,baseQ,advanceQ));
// q=0, r=0 and every finite low digit checked; further transitions follow below.
const appendRow=entries.get('beta_append');if(!appendRow)throw Error('missing beta append');const lucRow=entries.get('scope_lucas_all');lemma('scope_lucas_bundle',[],[],and(every(appendRow.xs,impl(...appendRow.hs,appendRow.goal)),every(lucRow.xs,impl(...lucRow.hs,lucRow.goal))),both(use('beta_append'),use('scope_lucas_all')));
const scale0=(p,q,t,z,h)=>apply('scope_lucas_all',[p],[ 'hyp' ]); // actual application below via instantiated full graph law
const pPositive=apply('nat_prime_pos',[p]);
const hq=use('scope_lucas_all',p);const firstIdx=(Q,T,Z,H)=>invoke([q1,r1,t1,j1,z1,l1,h1],A(q1,r1,t1,j1,z1,l1,h1),M(p,z1,mul(l1,h1)),[Q,0,T,0,Z,1,H],[pPositive,pPositive,moveC(mul(p,Q),mul(p,T),idx(Q,0),idx(T,0),Z),use('choose_first',0),'hyp'],apply('scope_lucas_all',[p],['hyp']));
lemma('scope_lucas_scaled',[p,q,t,z,h],[Pr(p),C(mul(p,q),mul(p,t),z),C(q,t,h)],M(p,z,h),change(i=>M(p,z,i),mul(1,h),h,'ring',firstIdx(q,t,z,h)));
const scaleProp=k=>every([w,z,h],impl(Pow(p,k,w),C(mul(w,q),mul(w,t),z),C(q,t,h),M(p,z,h)));
const zW1=moveC(mul(w,q),mul(w,t),q,t,z,via(mul(1,q),congr(i,mul(i,q),w,1,zeroPower(p,w)),'ring'),via(mul(1,t),congr(i,mul(i,t),w,1,zeroPower(p,w)),'ring'));
const scaleBase=gens([w,z,h],intros(3,eqM(z,h,sameChoose(q,t,z,h,zW1,'hyp'))));
const pMulEq=via(mul(u,p),nextPower(p,r,u,w),'ring');
const moved=moveC(mul(w,q),mul(w,t),mul(p,mul(u,q)),mul(p,mul(u,t)),z,via(mul(mul(u,p),q),congr(i,mul(i,q),w,mul(u,p),nextPower(p,r,u,w)),'ring'),via(mul(mul(u,p),t),congr(i,mul(i,t),w,mul(u,p),nextPower(p,r,u,w)),'ring'));
const scaleStep=gens([w,z,h],intros(3,readPower(p,r,u,readChoose(mul(u,q),mul(u,t),x,mtrans(p,z,x,h,apply('scope_lucas_scaled',[p,mul(u,q),mul(u,t),z,x],['hyp',moved,'hyp']),invoke([q1,z1,h1],[Pow(p,r,q1),C(mul(q1,q),mul(q1,t),z1),C(q,t,h1)],M(p,z1,h1),[u,x,h]))))));
lemma('scope_lucas_scaled_power',[p,q,t],[Pr(p)],all(r,scaleProp(r)),induct(r,scaleBase,scaleStep));
const ls=entries.get('scope_lucas_scaled'),lp=entries.get('scope_lucas_scaled_power');lemma('scope_lucas_scaled_bundle',[],[],conj(every(appendRow.xs,impl(...appendRow.hs,appendRow.goal)),every(ls.xs,impl(...ls.hs,ls.goal)),every(lp.xs,impl(...lp.hs,lp.goal))),both(use('beta_append'),both(use('scope_lucas_scaled'),use('scope_lucas_scaled_power'))));
function alpha(term,env){if(Array.isArray(term))return term.map(x=>alpha(x,env));if(term?.op){let x=fresh('fresh_'+term.x.name),e=new Map(env);e.set(term.x,x);return {...term,x,args:term.args.map((a,i)=>alpha(a,term.positions.includes(i)?e:env))}}return env.get(term)??term}
function formal(id){let row=entries.get(id),xs=row.xs.map(x=>fresh('arg_'+x.name)),ren=new Map(row.xs.map((x,i)=>[x,xs[i]])),hs=row.hs.map(x=>alpha(x,ren)),goal=alpha(row.goal,ren);return {xs,hs,goal,form:every(xs,impl(...hs,goal))}}
const Root=formal('scope_lucas_bundle').form,App=formal('beta_append').form,Core=formal('scope_lucas_all'),Scale=formal('scope_lucas_scaled'),PowerScale=formal('scope_lucas_scaled_power');
const fromRoot=invoke(Core.xs,Core.hs,Core.goal,[p],['hyp'],right(App,'hyp'));
const condScale=change(i=>M(p,z,i),mul(1,h),h,'ring',invoke([q1,r1,t1,j1,z1,l1,h1],A(q1,r1,t1,j1,z1,l1,h1),M(p,z1,mul(l1,h1)),[q,0,t,0,z,1,h],[pPositive,pPositive,moveC(mul(p,q),mul(p,t),idx(q,0),idx(t,0),z),use('choose_first',0),'hyp'],fromRoot));
const scaleFormal=gens([p,q,t,z,h],intros(3,condScale));
const conditionalPowerStep=gens([w,z,h],intros(3,readPower(p,r,u,readChoose(mul(u,q),mul(u,t),x,mtrans(p,z,x,h,invoke(Scale.xs,Scale.hs,Scale.goal,[p,mul(u,q),mul(u,t),z,x],['hyp',moved,'hyp'],'hyp'),invoke([q1,z1,h1],[Pow(p,r,q1),C(mul(q1,q),mul(q1,t),z1),C(q,t,h1)],M(p,z1,h1),[u,x,h]))))));
const powerFormal=gens([p,q,t],intro(induct(r,scaleBase,conditionalPowerStep)));
lemma('scope_lucas_scale_component',[],[Root],and(Scale.form,PowerScale.form),have(Scale.form,scaleFormal,both('hyp',powerFormal)));
export const helpers=[...entries].filter(([id])=>id.startsWith('scope_lucas_')).map(([id,r])=>[id,r.formula,r.script]);










