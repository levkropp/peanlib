import {helpers as earlier} from '../nat-bit14/testbit-helpers.mjs';
import {entries,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,ex,gens,gen,intro,intros,mp,both,left,right,unpack,obtain,witness,via,sym,rw,lemma,apply,use,have,invoke,spec,cases,absurd,induct,congr} from '../../tools/calculus.mjs';
import {refl,zero,plus,times,weaken,change,convert,ltLe,leLt,posSucc,posPred,succLe,strict,unsucc,notLt,eqLE,ne,conflict,fromEq,notLe,trans,timesLt,plusLt,cancel,prev} from '../../tools/order.mjs';
import {power as P,quotient as Q,remainder as R} from '../../tools/graphs.mjs';
import {readPower} from '../../tools/recursion.mjs';
import {nextPower,zeroPower} from '../../tools/power.mjs';
import {powPos} from '../../tools/fact.mjs';
import {entry as E} from '../../tools/sequence.mjs';
import {readEntry,sameEntry} from '../../tools/entry.mjs';
const [b,n,k,a,c,x,d,p,q,r,i,j,h,t,w,u,vv,z]=vars('accBase accN accK accCode accStride accQuot accDigit accPower accOut accR accI accJ accH accT accW accU accV accZ')
const Step=every([j,u,vv],impl(lt(j,k),E(a,c,j,u),E(a,c,s(j),vv),Q(u,b,vv)))
const [apow,aval]=vars('accessPowerBound accessValueBound');const At=i=>imp(le(i,k),every([apow,aval],impl(P(b,i,apow),E(a,c,i,aval),Q(n,apow,aval))))
const qOne=apply('division_quotient',[n,1,n,0],[both(posSucc(0),'ring')])
const base=intro(gens([t,z],intros(2,change(u=>Q(n,t,u),n,z,sym(sameEntry(a,c,0,z,n,'hyp','hyp')),change(u=>Q(n,u,n),1,t,sym(zeroPower(b,t,'hyp')),qOne)))))
const inductionAt=invoke([apow,aval],[P(b,i,apow),E(a,c,i,aval)],Q(n,apow,aval),[h,w],['hyp','hyp'],mp(le(i,k),'hyp',weaken(i,k,'hyp')))
const stepAt=invoke([j,u,vv],[lt(j,k),E(a,c,j,u),E(a,c,s(j),vv)],Q(u,b,vv),[i,w,z],['hyp','hyp','hyp'])
const qComp=apply('scope_bit_digit_div_comp',[n,h,b,w,z],[powPos(b,i,h,'hyp','hyp'),'hyp',inductionAt,stepAt])
const advance=intro(gens([t,z],intros(2,readPower(b,i,h,obtain(w,E(a,c,i,w),readEntry(a,c,i),change(t=>Q(n,t,z),mul(h,b),t,sym(nextPower(b,i,h,t,'hyp','hyp')),qComp))))))
const qAt=invoke([apow,aval],[P(b,k,apow),E(a,c,k,aval)],Q(n,apow,aval),[p,x],['hyp','hyp'],mp(le(k,k),spec(j,At(j),k,'hyp'),refl(k)))
const proof=have(all(i,At(i)),induct(i,base,advance),apply('remainder_unique',[q,b,d,r],[change(t=>R(t,b,d),x,q,sym(apply('quotient_unique',[n,p,q,x],['hyp',qAt])),'hyp'),'hyp']))
lemma('scope_digit_access_code',[b,n,k,a,c,x,d,p,q,r],[lt(0,b),E(a,c,0,n),Step,E(a,c,k,x),R(x,b,d),P(b,k,p),Q(n,p,q),R(q,b,r)],eq(d,r),proof)
const f=id=>{const y=entries.get(id);return every(y.xs,impl(...y.hs,y.goal))}
lemma('scope_digit_access',[],[],and(f('beta_append'),f('scope_digit_access_code')),both(use('beta_append'),use('scope_digit_access_code')))
export const helpers=[...entries].filter(([id])=>id.startsWith('scope_digit_access')||id==='scope_bit_digit_div_comp').map(([id,r])=>[id,r.formula,r.script])
