import './divisor-power-prime-helper.mjs'
import {entries,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,ex,gens,gen,intro,intros,mp,both,left,right,unpack,obtain,witness,via,sym,lemma,apply,use,have,invoke,spec,cases,absurd,induct,congr} from '../../../tools/calculus.mjs'
import {refl,zero,plus,times,weaken,change,convert,ltLe,leLt,posSucc,posPred,succLe,strict,unsucc,notLt,eqLE,ne,conflict,fromEq,notLe,trans,timesLt} from '../../../tools/order.mjs'
import {divides as dvd,prime as Pr,either} from '../../../tools/sequence.mjs'
import {reverse,forward,pos,iff,dvdLE} from '../../../tools/divisibility.mjs'
import {bound,nonzero} from '../../../tools/prime.mjs'
import {power as P} from '../../../tools/graphs.mjs'
import {dividesThrough,selfDvd} from '../../../tools/euclid.mjs'
import {onePower,zeroPower,nextPower,setPower} from '../../../tools/power.mjs'
import {readPower} from '../../../tools/recursion.mjs'
import {withPrime} from '../../../tools/prime-divisors.mjs'
import {mulCancel} from '../../../tools/mod-cancel.mjs'
const [p,m,d,x,q,c,y,w,j,k,l,r,z,b]=vars('pwPrime pwExp pwDivisor pwValue pwOtherPrime pwC pwY pwW pwI pwK pwL pwR pwZ pwB')
const dividesPow=(p,d,k)=>{const u=v('powerOut');return all(u,imp(P(p,k,u),dvd(d,u)))}
const rep=(p,d,k)=>{const u=v('repPower');return all(u,imp(P(p,k,u),eq(d,u)))}
const repBound=(p,m,d)=>{const j=v('exponentWitness');return ex(j,and(le(j,m),rep(p,d,j)))}
const indProp=m=>every([d,x],impl(P(p,m,x),dvd(d,x),repBound(p,m,d)))
const repOne=gen(y,intro(via(1,'hyp',sym(zeroPower(p,y,'hyp')))))
const dOneBase=apply('dvd_one',[d],[change(t=>dvd(d,t),x,1,zeroPower(p,x,'hyp'),'hyp')])
const base=gens([d,x],intros(2,have(eq(d,1),dOneBase,witness(0,both(zero(0),repOne)))))
const qDvdX=dividesThrough(q,d,x)
const qDvdP=invoke([j,l],[P(p,j,l),dvd(q,l)],dvd(q,p),[s(m),x],['hyp',qDvdX],apply('scope_minfac_prime_dvd_pow',[q,p]))
const qEqP=forward(dvd(q,p),eq(q,p),apply('nat_prime_dvd_prime_iff_eq',[q,p]),qDvdP)
const pDvdD=change(t=>dvd(t,d),q,p,qEqP,'hyp')
const deq=eq(mul(p,c),d)
const xeq=nextPower(p,m,y,x,'hyp','hyp')
const productCancel=via(mul(mul(p,c),w),'ring',mul(d,w),congr(j,mul(j,w),mul(p,c),d),x,'hyp',xeq)
const cDvdY=obtain(w,eq(mul(d,w),x),'hyp',witness(w,mulCancel(mul(c,w),y,p,productCancel,nonzero(p,weaken(1,p,bound(p))))))
const ihRep=invoke([j,l],[P(p,m,l),dvd(j,l)],repBound(p,m,j),[c,y],['hyp',cDvdY])
const bEqC=invoke([l],[P(p,j,l)],eq(c,l),[b])
const congrRep=gen(z,intro(readPower(p,j,b,via(mul(p,c),sym(),mul(p,b),congr(l,mul(p,l),c,b,bEqC),mul(b,p),'ring',sym(nextPower(p,j,b,z,'hyp','hyp'))))))
const nextRep=obtain(j,and(le(j,m),rep(p,c,j)),ihRep,unpack([le(j,m),rep(p,c,j)],'hyp',witness(s(j),both(succLe(j,m),congrRep))))
const stepNonone=withPrime(d,q,obtain(c,deq,pDvdD,readPower(p,m,y,nextRep)))
const step=gens([d,x],intros(2,cases(repBound(p,s(m),d),eq(d,1),witness(0,both(zero(s(m)),repOne)),stepNonone)))
lemma('scope_prime_power_divisor_induct',[p],[Pr(p)],all(m,indProp(m)),induct(m,base,step))
const powDvdForward=readPower(p,m,x,invoke([j,l,r],[P(p,j,r),dvd(l,r)],repBound(p,j,l),[m,d,x],['hyp',invoke([j],[P(p,m,j)],dvd(d,j),[x])],apply('scope_prime_power_divisor_induct',[p])))
const powDvdBackward=gen(x,intro(obtain(j,and(le(j,m),rep(p,d,j)),'hyp',unpack([le(j,m),rep(p,d,j)],'hyp',readPower(p,j,y,change(t=>dvd(t,x),y,d,sym(invoke([k],[P(p,j,k)],eq(d,k),[y])),apply('power_dvd_of_le',[p,j,m,y,x])))))))
lemma('scope_prime_power_divisor_iff',[p,m,d],[Pr(p)],iff(dividesPow(p,d,m),repBound(p,m,d)),both(intro(powDvdForward),intro(powDvdBackward)))


