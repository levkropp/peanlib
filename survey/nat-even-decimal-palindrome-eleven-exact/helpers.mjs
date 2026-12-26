import '../../tools/proofs.mjs';import {entries,vars,s,add,mul,eq,conj,all,every,impl,gen,intro,lemma,use,apply,both,induct,invoke,witness,witnesses,via,sym} from '../../tools/calculus.mjs';import {power as P,modEq as M} from '../../tools/graphs.mjs';import {divides as D} from '../../tools/sequence.mjs';import {readPower,samePower} from '../../tools/recursion.mjs';import {powerValue,setPower} from '../../tools/power.mjs';import {change} from '../../tools/order.mjs';import {mtrans} from '../../tools/modular.mjs';
const [k,p,u,x,w,z,t]=vars('palK palP palU palX palW palZ palT');
const base=change(t=>M(11,t,1),1,p,sym(apply('power_at_zero',[mul(10,10),p])),witnesses([0,0],'ring'));
const ih=invoke([z],[P(mul(10,10),k,z)],M(11,z,1),[u]);
const congruence=apply('nat_mod_eq_mul',[11,u,1,mul(10,10),1],[ih,witnesses([0,9],'ring')]);
const step=readPower(mul(10,10),k,u,change(t=>M(11,t,1),mul(u,mul(10,10)),p,sym(apply('power_at_succ',[mul(10,10),k,u,p])),change(t=>M(11,mul(u,mul(10,10)),t),mul(1,1),1,'ring',congruence)));
lemma('scope_pal_pow_square',[],[],all(k,all(p,impl(P(mul(10,10),k,p),M(11,p,1)))),induct(k,gen(p,intro(base)),gen(p,intro(step))));
const p2=use('power_at_two',10);
const p10=invoke([z,k],[P(mul(10,10),k,z)],P(10,mul(2,k),z),[u,k],['hyp'],apply('power_mul_exponents',[10,2,mul(10,10)],[p2]));
// Correct binder order of the imported multiplication theorem is k then value.
const p10b=invoke([t,z],[P(mul(10,10),t,z)],P(10,mul(2,t),z),[k,u],['hyp'],apply('power_mul_exponents',[10,2,mul(10,10)],[p2]));
lemma('scope_pal_even_power',[k,p],[P(10,mul(2,k),p)],M(11,p,1),readPower(mul(10,10),k,u,change(t=>M(11,t,1),u,p,samePower(10,mul(2,k),u,p,p10b),invoke([z],[P(mul(10,10),k,z)],M(11,z,1),[u],['hyp'],use('scope_pal_pow_square',k)))));
const px=change(t=>M(11,mul(p,x),t),mul(1,x),x,'ring',apply('nat_mod_eq_mul_right',[11,p,1,x],[apply('scope_pal_even_power',[k,p])]));
const wx=change(t=>M(11,add(w,mul(p,x)),t),add(0,x),x,'ring',apply('nat_mod_eq_add',[11,w,0,mul(p,x),x],[apply('dvd_mod_eq_zero_nat',[11,w]),px]));
const scaled=apply('nat_mod_eq_mul_left',[11,add(w,mul(p,x)),x,10],[wx]),outer=apply('nat_mod_eq_add_left',[11,mul(10,add(w,mul(p,x))),mul(10,x),x],[scaled]);
const eleven=apply('dvd_mod_eq_zero_nat',[11,add(x,mul(10,x))],[witness(x,'ring')]);
lemma('scope_pal_wrap',[k,x,w,p],[P(10,mul(2,k),p),D(11,w)],D(11,add(x,mul(10,add(w,mul(p,x))))),apply('mod_eq_zero_dvd',[11,add(x,mul(10,add(w,mul(p,x))))],[mtrans(11,add(x,mul(10,add(w,mul(p,x)))),add(x,mul(10,x)),0,outer,eleven)]));
const labels=['power_total','scope_pal_wrap'];const F=id=>{let x=entries.get(id);return every(x.xs,impl(...x.hs,x.goal))};lemma('scope_pal_bundle',[],[],conj(...labels.map(F)),labels.map(x=>use(x)).reduceRight((b,a)=>both(a,b)));export const helpers=[...entries].map(([id,r])=>[id,r.formula,r.script]);

