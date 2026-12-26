import './lucas-core-helpers.mjs';
import {entries,vars,v as fresh,s,add,mul,eq,lt,le,neg,and,imp,impl,conj,all,every,exists,lemma,use,apply,both,left,right,intro,intros,gen,gens,mp,obtain,obtainAll,unpack,via,sym,congr,invoke,induct,spec,have,cases,witness,witnesses,absurd} from '../../tools/calculus.mjs';
import {refl,zero,weaken,fromEq,strict,change,posSucc,ne,conflict,plus,posMul,unsucc,trans,eqLE,ltLe,leLt,convert,plusLt,times} from '../../tools/order.mjs';
import {choose as C,power as Pow,quotient as Q,remainder as R,division as D,modEq as M} from '../../tools/graphs.mjs';
import {prime as Pr} from '../../tools/sequence.mjs';import {readPower,samePower} from '../../tools/recursion.mjs';import {readChoose} from '../../tools/pascal.mjs';import {sameChoose,firstChoose} from '../../tools/choose.mjs';import {zeroPower,nextPower} from '../../tools/power.mjs';import {readQ} from '../../tools/log-division.mjs';import {readR} from '../../tools/mod-order.mjs';import {openQ} from '../../tools/division.mjs';import {product,multiply,peelProduct,uniqueProduct} from '../../tools/product.mjs';import {sameMod,changeM,mtrans} from '../../tools/modular.mjs';
const [p,n,k,m,q,t,i,w,v,x,y,z,h,a,b,c,d,e,f,g,j,qn,qk,rn,rk,bn,bk,l1,l2,q1,q2,r1,r2,p1,p2,u1,u2,v1,v2,z1,z2,i1,j1] = vars('digP digN digK digM digQ digT digI digW digV digX digY digZ digH digA digB digC digD digE digF digG digJ digQN digQK digRN digRK digBN digBK digL1 digL2 digQ1 digQ2 digR1 digR2 digP1 digP2 digU1 digU2 digV1 digV2 digZ1 digZ2 digI1 digJ1');
const term=(p,n,k)=>(i,z)=>{const [w,q,t,r,s]=vars('digPow digQuotN digQuotK digRemN digRemK');return exists([w,q,t,r,s],conj(Pow(p,i,w),Q(n,w,q),Q(k,w,t),R(q,p,r),R(t,p,s),C(r,s,z)))};
const T=(p,n,k,i,z)=>term(p,n,k)(i,z);const fields=(i,z,w,q,t,r,s)=>[Pow(p,i,w),Q(n,w,q),Q(k,w,t),R(q,p,r),R(t,p,s),C(r,s,z)];const opTerm=(i,z,w,q,t,r,s,d,h='hyp')=>obtainAll([w,q,t,r,s],conj(...fields(i,z,w,q,t,r,s)),h,unpack(fields(i,z,w,q,t,r,s),'hyp',d));
const posP=apply('nat_prime_pos',[p]);const powerPos=(i,w)=>invoke([i1,z1],[Pow(p,i1,z1)],lt(0,z1),[i,w],['hyp'],apply('power_pos',[p],[posP]));
const qEq=(n,m,q,t,ps=[])=>apply('quotient_unique',[n,m,q,t],ps);const rEq=(n,m,r,s,ps=[])=>apply('remainder_unique',[n,m,r,s],ps);
const termTotal=(i,z)=>readPower(p,i,w,readQ(n,w,qn,readQ(k,w,qk,readR(qn,p,rn,readR(qk,p,rk,readChoose(rn,rk,z,witnesses([z,w,qn,qk,rn,rk],conjProof(['hyp','hyp','hyp','hyp','hyp','hyp']))))))));
const conjProof=xs=>xs.reduceRight((b,a)=>both(a,b));
const termUnique=(i,x,y)=>{
 let ans=sameChoose(v1,v2,x,y,change(j=>C(v1,j,x),r2,v2,'hyp',change(j=>C(j,r2,x),r1,v1,'hyp','hyp')),'hyp');
 ans=have(eq(r2,v2),rEq(u2,p,r2,v2,[change(j=>R(j,p,r2),q2,u2,'hyp','hyp'),'hyp']),ans);
 ans=have(eq(r1,v1),rEq(u1,p,r1,v1,[change(j=>R(j,p,r1),q1,u1,'hyp','hyp'),'hyp']),ans);
 ans=have(eq(q2,u2),qEq(k,p2,q2,u2,[change(j=>Q(k,j,q2),p1,p2,'hyp','hyp'),'hyp']),ans);
 ans=have(eq(q1,u1),qEq(n,p2,q1,u1,[change(j=>Q(n,j,q1),p1,p2,'hyp','hyp'),'hyp']),ans);
 ans=have(eq(p1,p2),samePower(p,i,p1,p2),ans);
 return opTerm(i,x,p1,q1,q2,r1,r2,opTerm(i,y,p2,u1,u2,v1,v2,ans));
};
// A proper quotient composition derives a single division graph by concatenating two remainder digits.
const innerR=add(mul(m,b),a);const innerLt=ltLe(innerR,mul(m,s(b)),mul(m,p),convert(s(innerR),mul(m,s(b)),s(add(a,mul(m,b))),add(m,mul(m,b)),plusLt(a,m,mul(m,b),mul(m,b),'hyp',refl(mul(m,b)))),times(m,m,s(b),p,refl(m),'hyp'));
const innerEq=via(add(mul(m,add(mul(p,t),b)),a),'ring',add(mul(m,q),a),congr(i,add(mul(m,i),a),add(mul(p,t),b),q),'hyp');
const comp=apply('division_quotient',[n,mul(m,p),t,innerR],[both(innerLt,innerEq)]);
lemma('scope_lucas_digit_quotient_comp',[n,m,p,q,t],[lt(0,m),lt(0,p),Q(n,m,q),Q(q,p,t)],Q(n,mul(m,p),t),openQ(n,m,q,a,openQ(q,p,t,b,comp,'hyp','hyp'),'hyp','hyp'));
const F=(i,z)=>product(term(p,n,k),i,z);
// Definition-level total and unique product graph generated once from the actual digit coefficient relation.
multiply('scope_lucas_digit_prod',[p,n,k],term(p,n,k),i=>termTotal(i,z),(i,x,y)=>termUnique(i,x,y));
function alpha(term,env){if(Array.isArray(term))return term.map(x=>alpha(x,env));if(term?.op){let x=fresh('a_'+term.x.name),e=new Map(env);e.set(term.x,x);return {...term,x,args:term.args.map((a,i)=>alpha(a,term.positions.includes(i)?e:env))}}return env.get(term)??term}
function formal(id){let row=entries.get(id),xs=row.xs.map(x=>fresh('b_'+x.name)),ren=new Map(row.xs.map((x,i)=>[x,xs[i]])),hs=row.hs.map(x=>alpha(x,ren)),goal=alpha(row.goal,ren);return {xs,hs,goal,form:every(xs,impl(...hs,goal))}}
const Root=formal('scope_lucas_bundle').form,App=formal('beta_append').form,Core=formal('scope_lucas_all');
const args=(i,w,q,t,z,h,f)=>[Pow(p,i,w),Q(n,w,q),Q(k,w,t),C(n,k,z),C(q,t,h),F(i,f)];const goal=(z,h,f)=>M(p,z,mul(h,f));
const pred=i=>{let [w,q,t,z,h,f]=vars('predPow predQ predT predZ predH predF');return every([w,q,t,z,h,f],impl(...args(i,w,q,t,z,h,f),goal(z,h,f)))};
const qOne=(n,q)=>qEq(n,1,q,n,[change(j=>Q(n,j,q),w,1,zeroPower(p,w),'hyp'),apply('division_quotient',[n,1,n,0],[both(posSucc(0),'ring')])]);
const qn0=qOne(n,q),qk0=qOne(k,t);const baseH= sameChoose(n,k,z,h,'hyp',change(j=>C(n,j,h),t,k,qk0,change(j=>C(j,t,h),q,n,qn0,'hyp')));
const base=gens([w,q,t,z,h,f],intros(6,sameMod(p,z,mul(h,f),via(h,baseH,mul(h,1),'ring',congr(j,mul(h,j),1,f,sym(apply('scope_lucas_digit_prod_zero',[p,n,k,f])))))));
const prevStep=(q0,middle,finish,N)=>{const comp=apply('scope_lucas_digit_quotient_comp',[N,v,p,q0,middle],[powerPos(i,v),posP,'hyp','hyp']);const eqNext=nextPower(p,i,v,w);const mq=change(j=>Q(N,j,middle),mul(v,p),w,sym(eqNext),comp);return qEq(N,w,middle,finish,[mq,'hyp'])};
const fromPrevQ=(N,q0,middle,finish)=>change(j=>Q(q0,p,j),middle,finish,prevStep(q0,middle,finish,N),'hyp');
const m1=invoke([p1,q1,q2,r1,r2,v1],args(i,p1,q1,q2,r1,r2,v1),goal(r1,r2,v1),[v,qn,qk,z,g,x],[], 'hyp');
const divN=apply('quot_rem',[qn,p,q,rn],[posP,'hyp','hyp']),divK=apply('quot_rem',[qk,p,t,rk],[posP,'hyp','hyp']);
const dnEq=right(lt(rn,p),divN),dkEq=right(lt(rk,p),divK);
const lc=invoke(Core.xs,Core.hs,Core.goal,[p],['hyp'],right(App,'hyp'));
const [lq,lr,lt0,lj,lz,ll,lh]=vars('coreLQ coreLR coreLT coreLJ coreLZ coreLL coreLH');
const coreArgs=[lt(lr,p),lt(lj,p),C(add(mul(p,lq),lr),add(mul(p,lt0),lj),lz),C(lr,lj,ll),C(lq,lt0,lh)];
const cl=change(j=>C(add(mul(p,q),rn),j,g),qk,add(mul(p,t),rk),sym(dkEq),change(j=>C(j,qk,g),qn,add(mul(p,q),rn),sym(dnEq),'hyp'));
const m2=invoke([lq,lr,lt0,lj,lz,ll,lh],coreArgs,M(p,lz,mul(ll,lh)),[q,rn,t,rk,g,y,h],[left(eq(add(mul(p,q),rn),qn),divN),left(eq(add(mul(p,t),rk),qk),divK),cl,'hyp','hyp'],lc);
const m2mul=apply('nat_mod_eq_mul_right',[p,g,mul(y,h),x],[m2]);
const lift=change(j=>M(p,z,j),mul(mul(y,h),x),mul(h,f),via(mul(h,mul(x,y)),'ring',congr(j,mul(h,j),mul(x,y),f,sym())),mtrans(p,z,mul(g,x),mul(mul(y,h),x),m1,m2mul));
const inner=readQ(qn,p,a,readQ(qk,p,b,have(Q(qn,p,q),fromPrevQ(n,qn,a,q),have(Q(qk,p,t),fromPrevQ(k,qk,b,t),readChoose(qn,qk,g,lift)))));
const step=gens([w,q,t,z,h,f],intros(6,peelProduct('scope_lucas_digit_prod',[p,n,k],term(p,n,k),i,f,x,y,opTerm(i,y,v,qn,qk,rn,rk,inner))));
lemma('scope_lucas_digit_component',[],[Root],every([p,n,k],imp(Pr(p),all(i,pred(i)))),gens([p,n,k],intro(induct(i,base,step))));
export const helpers=[...entries].filter(([id])=>id.startsWith('scope_lucas_')).map(([id,r])=>[id,r.formula,r.script]);
