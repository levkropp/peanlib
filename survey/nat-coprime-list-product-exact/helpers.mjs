import {helpers as oldCRT} from '../../survey/nat-rootlane-modeq-crt-list/list-helpers.mjs';
import {entries,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,ex,gen,gens,intro,intros,mp,both,left,right,obtain,witness,witnesses,via,sym,lemma,apply,use,invoke,induct,absurd,cases} from '../../tools/calculus.mjs';
import {refl,zero,weaken,change,ltLe,unsucc,strict,conflict} from '../../tools/order.mjs';import {coprime as C} from '../../tools/graphs.mjs';import {entry as E,divides as D} from '../../tools/sequence.mjs';import {sameEntry} from '../../tools/entry.mjs';import {forward,reverse,iff} from '../../tools/divisibility.mjs';import {factorLeft,factorRight} from '../../tools/scaling.mjs';import {flipC} from '../../tools/coprime.mjs';
const [a,b,c,d,n,K,i,j,x,y,p,P,k,z,f,g,h,u,w,e,sp,sx,pj,py,mpv]=vars('cpListC cpListD cpProdC cpProdD cpN cpK cpI cpJ cpX cpY cpP cpPnext cpIndex cpZ cpF cpG cpH cpU cpW cpE cpStepP cpStepX cpPropJ cpPropY cpModP');
const L=(j,x)=>E(a,b,j,x),R=(i,p)=>E(c,d,i,p),listTotal=all(k,imp(lt(k,n),ex(z,L(k,z)))),prodTotal=all(k,imp(le(k,n),ex(z,R(k,z)))),start=R(0,1),step=every([k,sp,sx],impl(lt(k,n),R(k,sp),L(k,sx),R(s(k),mul(sp,sx)))),hs=[listTotal,prodTotal,start,step];
const prop=i=>every([pj,py],impl(lt(pj,i),L(pj,py),C(py,K))),at=i=>every([mpv],impl(le(i,n),R(i,mpv),iff(prop(i),C(mpv,K))));
const C1=y=>reverse(C(1,y),imp('bot','bot'),use('nat_coprime_one_left_iff',y),intro('hyp'));
const baseCop=change(z=>C(z,K),1,P,sym(sameEntry(c,d,0,P,1)),C1(K)),invalid=gens([j,y],intros(2,absurd(conflict(j,0,'hyp',zero(j))))),base=gen(P,intros(2,both(intro(baseCop),intro(invalid))));
const haveProd=invoke([k],[le(k,n)],ex(z,R(k,z)),[i],[weaken(i,n,'hyp')]),haveEntry=invoke([k],[lt(k,n)],ex(z,L(k,z)),[i],['hyp']),stepProd=invoke([k,f,u],[lt(k,n),R(k,f),L(k,u)],R(s(k),mul(f,u)),[i,p,x],['hyp','hyp','hyp']),nextEq=sameEntry(c,d,s(i),P,mul(p,x),'hyp',stepProd);
const ih=invoke([f],[le(i,n),R(i,f)],iff(prop(i),C(f,K)),[p],[weaken(i,n,'hyp'),'hyp']),oldProp=gens([j,y],intros(2,invoke([f,u],[lt(f,s(i)),L(f,u)],C(u,K),[j,y],[ltLe(j,i,s(i),'hyp',use('le_succ',i)),'hyp']))),head=invoke([f,u],[lt(f,s(i)),L(f,u)],C(u,K),[i,x],[refl(s(i)),'hyp']);
const old=forward(prop(i),C(p,K),ih,oldProp),merge=apply('scope_crt_coprime_mul',[p,x,K],[old,head]);const go=intro(change(z=>C(z,K),mul(p,x),P,sym(nextEq),merge));
const cop=change(z=>C(z,K),P,mul(p,x),nextEq,'hyp'),cp=apply('nat_coprime_of_dvd_left',[p,mul(p,x),K],[factorLeft(p,x),cop]),cx=apply('nat_coprime_of_dvd_left',[x,mul(p,x),K],[factorRight(p,x),cop]);
const backOld=reverse(prop(i),C(p,K),ih,cp),fromHead=change(z=>C(z,K),x,y,sameEntry(a,b,i,x,y,'hyp',change(z=>L(z,y),j,i,'hyp','hyp')),cx),fromTail=invoke([f,u],[lt(f,i),L(f,u)],C(u,K),[j,y],[strict(j,i,unsucc(j,i,'hyp'),'hyp'),'hyp'],backOld),back=intro(gens([j,y],intros(2,cases(C(y,K),eq(j,i),fromHead,fromTail))));
const adv=gen(P,intros(2,obtain(p,R(i,p),haveProd,obtain(x,L(i,x),haveEntry,both(go,back)))));lemma('scope_cop_list_prefix',[a,b,c,d,n,K],hs,all(i,at(i)),induct(i,base,adv));
lemma('scope_cop_list_final',[a,b,c,d,n,K,p],[...hs,R(n,p)],iff(prop(n),C(p,K)),invoke([i,P],[le(i,n),R(i,P)],iff(prop(i),C(P,K)),[n,p],[refl(n),'hyp'],apply('scope_cop_list_prefix',[a,b,c,d,n,K],hs.map(_=>'hyp'))));
const labs=['beta_append','scope_cop_list_final','coprime_symm'];const F=id=>{let x=entries.get(id);return every(x.xs,impl(...x.hs,x.goal))};lemma('scope_cop_list_bundle',[],[],conj(...labs.map(F)),labs.map(x=>use(x)).reduceRight((b,a)=>both(a,b)));
export const helpers=[...entries].map(([id,r])=>[id,r.formula,r.script]);

