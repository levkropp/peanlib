// First-order primitive-order factor lemma for arithmetic progression route.
// This is an arithmetic prerequisite only, not yet an exact Mathlib source credit.
import '../../tools/proofs.mjs';
import {pathToFileURL}from'node:url';
import {vars,s,add,mul,eq,neg,and,all,ex,impl,gen,intro,intros,cases,absurd,obtain,unpack,witness,via,sym,congr,both,have,invoke,induct,lemma,request,apply,use,mp} from '../../tools/calculus.mjs';
import {power as P,modEq as M,coprime as C} from '../../tools/graphs.mjs';
import {divides as D,prime as Pr} from '../../tools/sequence.mjs';
import {zeroPower,peelPower} from '../../tools/power.mjs';
import {change} from '../../tools/order.mjs';
import {changeM,mtrans,msym} from '../../tools/modular.mjs';
import {mulDivides,cancelCoprime}from'../../tools/scaling.mjs';
import {primeSplit}from'../../tools/prime.mjs';
import {forward,iff}from'../../tools/divisibility.mjs';
import {readPower,samePower}from'../../tools/recursion.mjs';
import {json,here,sha,line}from'../../tools/environment.mjs';
import {prover,saveResult,installReplayArtifacts}from'../../tools/prover.mjs';
const[p,u,t,w,x,y,z,j,a,d,k]=vars('primitiveP primitiveU primitiveT primitiveW primitiveX primitiveY primitiveZ primitiveJ primitiveA primitiveD primitiveK');
const b=add(u,1),R=(t,w)=>ex(y,and(eq(w,add(mul(u,y),1)),M(p,y,t))),Rparts=(t,w,y)=>[eq(w,add(mul(u,y),1)),M(p,y,t)],prop=t=>all(w,impl(P(b,t,w),R(t,w)));
const base=gen(w,intro(witness(0,both(via(1,zeroPower(b,w),'ring'),use('nat_mod_eq_refl',p,0)))));
const ux=mul(u,x),uy=mul(u,y),next=add(y,x);
const xmod=changeM(p,x,1,add(uy,1),add(0,1),apply('nat_mod_eq_add_right',[p,uy,0,1],[apply('dvd_mod_eq_zero_nat',[p,uy],[mulDivides(p,u,y)])]),sym(),'ring');
const nextEq=via(mul(x,b),'hyp',add(ux,x),'ring',add(ux,add(uy,1)),congr(j,add(ux,j),x,add(uy,1)),'ring');
const nextMod=changeM(p,next,s(t),add(y,x),add(t,1),apply('nat_mod_eq_add',[p,y,t,x,1],['hyp',xmod]),'ring','ring');
const step=gen(w,intro(peelPower(b,t,w,x,obtain(y,and(...Rparts(t,x,y)),invoke([z],[P(b,t,z)],R(t,z),[x]),unpack(Rparts(t,x,y),'hyp',witness(next,both(nextEq,nextMod)))))));
lemma('primitive_ratio_congruence',[p,u],[D(p,u)],all(t,prop(t)),induct(t,base,step));
const Rnon=(w)=>ex(y,and(eq(w,add(mul(u,y),1)),neg(D(p,y))));
const nondiv=intro(mp(D(p,t),'hyp',apply('mod_eq_zero_dvd',[p,t],[mtrans(p,t,y,0,msym(p,y,t),apply('dvd_mod_eq_zero_nat',[p,y]))])));
lemma('primitive_ratio_nondiv',[p,u,t,w],[D(p,u),neg(D(p,t)),P(b,t,w)],Rnon(w),obtain(y,and(...Rparts(t,w,y)),invoke([k,z],[P(b,k,z)],R(k,z),[t,w],['hyp'],apply('primitive_ratio_congruence',[p,u])),unpack(Rparts(t,w,y),'hyp',witness(y,both('hyp',nondiv)))));
const ratioPow=readPower(b,t,x,obtain(y,and(eq(x,add(mul(u,y),1)),neg(D(p,y))),apply('primitive_ratio_nondiv',[p,u,t,x]),unpack([eq(x,add(mul(u,y),1)),neg(D(p,y))],'hyp',witness(y,both(via(x,samePower(a,mul(d,t),w,x,'hyp',invoke([k,z],[P(b,k,z)],P(a,mul(d,k),z),[t,x],['hyp'],apply('power_mul_exponents',[a,d,b]))),'hyp'),'hyp')))));
lemma('primitive_exponent_quotient',[p,a,d,t,u,w],[D(p,u),neg(D(p,t)),P(a,d,b),P(a,mul(d,t),w)],Rnon(w),ratioPow);
const [q,e,f,g,r,v]=vars('primitiveQ primitiveE primitiveF primitiveG primitiveR primitiveV');
const pdivProp=r=>all(v,impl(P(p,r,v),D(q,v),D(q,p)));
const pdivBase=gen(v,intros(2,absurd(mp(D(q,1),apply('nat_prime_not_dvd_one',[q]),change(j=>D(q,j),v,1,zeroPower(p,v),'hyp')))));
const pdivStep=gen(v,intros(2,peelPower(p,r,v,x,have(D(q,mul(x,p)),change(j=>D(q,j),v,mul(x,p),'hyp','hyp'),cases(D(q,p),D(q,x),invoke([z],[P(p,r,z),D(q,z)],D(q,p),[x]),primeSplit(q,x,p,'hyp','hyp'))))));
lemma('primitive_prime_dvd_power_base',[q,p],[Pr(q)],all(r,pdivProp(r)),induct(r,pdivBase,pdivStep));
const primeDvdBase=invoke([k,z],[P(p,k,z),D(q,z)],D(q,p),[r,v],['hyp','hyp'],apply('primitive_prime_dvd_power_base',[q,p]));
const equalPrim=forward(D(q,p),eq(q,p),apply('nat_prime_dvd_prime_iff_eq',[q,p]),primeDvdBase);
const noCommon=gen(q,intros(3,mp(D(p,y),'hyp',change(j=>D(j,y),q,p,equalPrim,'hyp'))));
lemma('primitive_prime_power_coprime',[p,r,v,y],[Pr(p),neg(D(p,y)),P(p,r,v)],C(v,y),apply('coprime_of_no_common_prime',[v,y],[noCommon]));
lemma('primitive_prime_power_mul_cancel',[p,r,v,u,y],[Pr(p),neg(D(p,y)),P(p,r,v)],iff(D(v,mul(u,y)),D(v,u)),apply('nat_coprime_dvd_mul_right',[u,y,v],[apply('primitive_prime_power_coprime',[p,r,v,y])]));
const eqProd=mp(eq(add(1,w),add(1,mul(u,y))),use('add_left_cancel',w,mul(u,y),1),via(add(w,1),'ring',add(mul(u,y),1),'hyp','ring'));
const valEq=change(j=>iff(D(v,j),D(v,u)),mul(u,y),w,sym(eqProd),apply('primitive_prime_power_mul_cancel',[p,r,v,u,y]));
lemma('primitive_exponent_preserves_prime_power',[p,a,d,t,u,w,r,v],[Pr(p),D(p,u),neg(D(p,t)),P(a,d,b),P(a,mul(d,t),add(w,1)),P(p,r,v)],iff(D(v,w),D(v,u)),obtain(y,and(eq(add(w,1),add(mul(u,y),1)),neg(D(p,y))),apply('primitive_exponent_quotient',[p,a,d,t,u,add(w,1)]),unpack([eq(add(w,1),add(mul(u,y),1)),neg(D(p,y))],'hyp',valEq)));
const names=['primitive_ratio_congruence','primitive_ratio_nondiv','primitive_exponent_quotient','primitive_prime_dvd_power_base','primitive_prime_power_coprime','primitive_prime_power_mul_cancel','primitive_exponent_preserves_prime_power'];
if(process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href){
const pa=json('pa.json'),known=new Set(pa.map(e=>e[0])),worker=prover(pa);try{for(const name of names.slice(Number(process.env.PRIMITIVE_STAGE_FROM??0))){const req=request(name);if(req[2][0]==='library')req[2][1]=req[2][1].filter(e=>!known.has(e[0]));const task=['pa',req[1],'?'],id=name+'_'+sha(line(task)).slice(0,16),result=await worker.verify(task,req,{retainArtifacts:true});if(!result.ok){console.log(JSON.stringify(result).slice(0,3000));throw Error('PA checker rejected '+name)};let dir=here('.work/primitive-progression-stage',id);saveResult(result,dir);installReplayArtifacts(result,dir);console.log('VERIFIED PA PREREQUISITE',name,id)}}finally{await worker.close()}









}

