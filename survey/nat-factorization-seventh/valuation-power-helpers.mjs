import {helpers as prior} from './factorization-helpers.mjs'
import {valuation as V,valAt} from '../nat-valuation10/valuation-helpers-next.mjs'
import {v,vars,s,add,mul,eq,le,lt,neg,imp,impl,and,all,every,ex,gen,gens,intro,intros,mp,pack,both,obtain,witness,via,sym,rw,lemma,apply,use,have,entries,invoke,induct,cases,absurd,congr} from '../../tools/calculus.mjs'
import {refl,zero,fromEq,trans,weaken,ltLe,leLt,notLt,notLe,posSucc,change,conflict,ne,strict,convert,times,posMul,posPred,plusLt,plus,timesLt} from '../../tools/order.mjs'
import {power as P,quotient as Q,sub} from '../../tools/graphs.mjs'
import {prime as Pr,divides as dvd} from '../../tools/sequence.mjs'
import {forward,reverse,iff,pos,dvdLE} from '../../tools/divisibility.mjs'
import {bound,nonzero} from '../../tools/prime.mjs'
import {readPower} from '../../tools/recursion.mjs'
import {zeroPower,nextPower,powerValue} from '../../tools/power.mjs'
import {powPos} from '../../tools/fact.mjs'
const [p,a,e,k,x,q,y,f,j,l,b,z,r]=vars('vp va ve vk vx vq vy vf vj vl vb vz vr')
const powerProp=k=>every([x,q],impl(P(a,k,x),V(p,x,q),eq(q,mul(k,e))))
const valZero=(n,n0,e)=>invoke([j],[V(p,n0,j)],eq(j,0),[e],[change(t=>V(p,t,e),n,n0,'hyp','hyp')],use(n0===0?'scope_valuation_val_zero_right':'scope_valuation_val_one_right',p))
const powBase=via(0,invoke([j],[V(p,1,j)],eq(j,0),[q],[change(t=>V(p,t,q),x,1,zeroPower(a,x,'hyp'),'hyp')],use('scope_valuation_val_one_right',p)),'ring')
const az=invoke([j],[V(p,0,j)],eq(j,0),[e],[change(t=>V(p,t,e),a,0,'hyp','hyp')],use('scope_valuation_val_zero_right',p))
const xz=apply('power_zero_base',[k,x],[change(t=>P(t,s(k),x),a,0,'hyp','hyp')])
const qz=invoke([j],[V(p,0,j)],eq(j,0),[q],[change(t=>V(p,t,q),x,0,xz,'hyp')],use('scope_valuation_val_zero_right',p))
const zeroStep=via(0,qz,mul(s(k),0),sym('ring'),congr(z,mul(s(k),z),0,e,sym(az)))
const powValue=nextPower(a,k,y,x,'hyp','hyp')
const ih=invoke([j,l],[P(a,k,j),V(p,j,l)],eq(l,mul(k,e)),[y,f],['hyp','hyp'])
const mulValue=invoke([j,l,b],[V(p,mul(y,a),j),V(p,y,l),V(p,a,b)],eq(j,add(l,b)),[q,f,e],[change(t=>V(p,t,q),x,mul(y,a),powValue,'hyp'),'hyp','hyp'],apply('scope_valuation_val_mul_prime',[p,y,a],['hyp',nonzero(y,powPos(a,k,y,pos(a))),'hyp']))
const nonzeroStep=readPower(a,k,y,obtain(f,V(p,y,f),use('scope_valuation_val_total',p,y),via(add(f,e),mulValue,add(mul(k,e),e),congr(z,add(z,e),f,mul(k,e),ih),'ring')))
lemma('scope_factorization_val_pow_induct',[p,a,e],[Pr(p),V(p,a,e)],all(k,powerProp(k)),induct(k,gens([x,q],intros(2,powBase)),gens([x,q],intros(2,cases(eq(q,mul(s(k),e)),eq(a,0),zeroStep,nonzeroStep)))))
const doPow=invoke([r,j,l],[P(a,r,j),V(p,j,l)],eq(l,mul(r,e)),[k,x,q],['hyp','hyp'],apply('scope_factorization_val_pow_induct',[p,a,e]))
lemma('scope_factorization_val_pow',[p,a,k],[Pr(p)],every([x,q,e],impl(P(a,k,x),V(p,x,q),V(p,a,e),eq(q,mul(k,e)))),gens([x,q,e],intros(3,doPow)))
const bVal0=invoke([j],[V(p,b,j)],eq(j,0),[e],['hyp'],apply('scope_valuation_val_distinct_primes',[p,b]))
const valPower=invoke([j,l,r],[P(b,k,j),V(p,j,l),V(p,b,r)],eq(l,mul(k,r)),[x,q,e],['hyp','hyp','hyp'],apply('scope_factorization_val_pow',[p,b,k]))
const zeroDistinct=obtain(e,V(p,b,e),use('scope_valuation_val_total',p,b),via(mul(k,e),valPower,mul(k,0),congr(j,mul(k,j),e,0,bVal0),'ring'))
lemma('scope_factorization_val_pow_distinct',[p,b,k],[Pr(p),Pr(b),neg(eq(p,b))],every([x,q],impl(P(b,k,x),V(p,x,q),eq(q,0))),gens([x,q],intros(2,zeroDistinct)))
const valPowBase=(p,k,x,e)=>invoke([j,l],[P(p,k,j),V(p,j,l)],eq(l,k),[x,e],['hyp','hyp'],apply('scope_valuation_val_base_pow',[p,k],[bound(p)]))
const valPowOther=(p,b,k,x,e)=>invoke([j,l],[P(b,k,j),V(p,j,l)],eq(l,0),[x,e],['hyp','hyp'],apply('scope_factorization_val_pow_distinct',[p,b,k]))
const mulPowerLeft=obtain(e,V(p,x,e),use('scope_valuation_val_total',p,x),obtain(f,V(p,y,f),use('scope_valuation_val_total',p,y),via(add(e,f),invoke([j,l,z],[V(p,mul(x,y),j),V(p,x,l),V(p,y,z)],eq(j,add(l,z)),[q,e,f],['hyp','hyp','hyp'],apply('scope_valuation_val_mul_prime',[p,x,y],['hyp',nonzero(x,powPos(p,k,x,weaken(1,p,bound(p)))),nonzero(y,powPos(b,r,y,weaken(1,b,bound(b))))])),add(k,f),congr(j,add(j,f),e,k,valPowBase(p,k,x,e)),add(k,0),congr(j,add(k,j),f,0,valPowOther(p,b,r,y,f)),'ring')))
lemma('scope_factorization_val_pow_mul_left',[p,b,k,r],[Pr(p),Pr(b),neg(eq(p,b))],every([x,y,q],impl(P(p,k,x),P(b,r,y),V(p,mul(x,y),q),eq(q,k))),gens([x,y,q],intros(3,mulPowerLeft)))
const mulPowerRight=obtain(e,V(b,x,e),use('scope_valuation_val_total',b,x),obtain(f,V(b,y,f),use('scope_valuation_val_total',b,y),via(add(e,f),invoke([j,l,z],[V(b,mul(x,y),j),V(b,x,l),V(b,y,z)],eq(j,add(l,z)),[q,e,f],['hyp','hyp','hyp'],apply('scope_valuation_val_mul_prime',[b,x,y],['hyp',nonzero(x,powPos(p,k,x,weaken(1,p,bound(p)))),nonzero(y,powPos(b,r,y,weaken(1,b,bound(b))))])),add(0,f),congr(j,add(j,f),e,0,valPowOther(b,p,k,x,e)),add(0,r),congr(j,add(0,j),f,r,valPowBase(b,r,y,f)),'ring')))
lemma('scope_factorization_val_pow_mul_right',[p,b,k,r],[Pr(p),Pr(b),neg(eq(b,p))],every([x,y,q],impl(P(p,k,x),P(b,r,y),V(b,mul(x,y),q),eq(q,r))),gens([x,y,q],intros(3,mulPowerRight)))
export const helpers=[...prior,...[...entries].filter(([id])=>/^scope_factorization_val_pow/.test(id)).map(([id,r])=>[id,r.formula,r.script])]
