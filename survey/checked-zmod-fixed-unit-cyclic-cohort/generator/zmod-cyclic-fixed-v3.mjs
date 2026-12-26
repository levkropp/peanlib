import '../tools/proofs.mjs'
import {vars,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr,request,pack} from '../tools/calculus.mjs'
import {zero,strict,conflict,ne,posSucc,change} from '../tools/order.mjs'
import {power as P,modEq as M} from '../tools/graphs.mjs'
import {either,divides as dvd} from '../tools/sequence.mjs'
import {msym,mtrans,changeM,sameMod} from '../tools/modular.mjs'
import {zeroPower,peelPower,onePower} from '../tools/power.mjs'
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
const proof=request(process.argv[3]||'scope_zmod_fixed_unit_cyclicity'),task=['pa',proof[1],'?'];console.log('bytes',JSON.stringify(proof).length);const worker=prover([]);try{const now=Date.now(),r=await worker.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log(JSON.stringify((r.trial.issues??[]).map(({reason,path,goal})=>({reason,path,goal}))).slice(0,5000));process.exitCode=1}else{saveResult(r,process.argv[2]);console.log('checked',Date.now()-now,'ms',r.evidence.verification.producerCommand)}}finally{await worker.close()}
