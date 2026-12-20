import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,
  intro,intros,mp,ap,pack,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,
  via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr} from './calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,prev,succLe,opposite,conflict,strict,ne,
  ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelLt,cancelMulLt,
  posSucc,posPred,posMul} from './order.mjs'
import {modEq as M,sub,remainder as R,quotient as Q,coprime as C,gcd as G,lcm as L} from './graphs.mjs'
import {divides as dvd,either} from './sequence.mjs'
import {pos,iff,factor,forward,reverse,contradict,dvdLE} from './divisibility.mjs'
import {subEq,subZero} from './truncated.mjs'
import {mtrans,msym,changeM,sameMod} from './modular.mjs'
import {congruentDvd} from './mod-cancel.mjs'
import {identity,readQ,readR,sameRemainder,remBound,residuesEqual} from './mod-order.mjs'
import {dividesThrough,sameDivisors,selfDvd,dvdZero,ga,gb,intoG,useG,
  commonOne,sameG,flipG,gTransfer} from './euclid.mjs'
import {mulCancel} from './mod-cancel.mjs'
import {flipC} from './coprime.mjs'
import {intoScaled,mulDivides,dividesMul,factorLeft,factorRight,
  scaleDvd,unscaleDvd,cancelCoprime} from './scaling.mjs'
import {la,lb,outL,useL,sameL,readGap,writeGap} from './lcm.mjs'

const [a,b,c,d,e,g,h,k,m,n,x,y,z,q,r,u,w,t]=vars(
  'a b c factor other gcd h k modulus n x y z quotient r u w temporary')
const lhsMul=mul(d,a),rhsMul=mul(d,b)
const reduced=(m,d,q)=>{
  const i=v('gap')
  return all(i,imp(dvd(m,mul(d,i)),dvd(q,i)))
}
const take=(m,d,q,x,p)=>{
  const i=v('gap')
  return invoke([i],[dvd(m,mul(d,i))],dvd(q,i),[x],[p])
}
const fwd=(a,b,h,e)=>{
  const l=mul(d,a),r=mul(d,b)
  const delta=via(mul(d,add(a,x)),'ring',congr(t,mul(d,t),add(a,x),b))
  return gap(x,a,b,writeGap(q,a,b,x,take(m,d,q,x,readGap(m,l,r,mul(d,x),h,delta))),e)
}
lemma('mod_eq_reduced',[m,a,b,d,q],[M(m,lhsMul,rhsMul),reduced(m,d,q)],M(q,a,b),
  cases(M(q,a,b),le(a,b),fwd(a,b),msym(q,b,a,fwd(b,a,msym(m,lhsMul,rhsMul),opposite(a,b)))))

const divmod=Q(m,g,q)
const multiple=dvd(m,mul(d,x)),mg=mul(g,q)
const id=apply('mul_quotient_of_dvd',[g,m,q],[ga(m,d,g)])
const swapD=(x,y,z,p='hyp')=>change(t=>dvd(x,t),mul(y,z),mul(z,y),'ring',p)
const scaled=intoScaled(m,d,g,x,m,factorRight(x,m),swapD(m,d,x))
const nonzero=intro(mp(eq(0,m),ne(0,m),sym(apply('dvd_zero_left',[m],[
  change(t=>dvd(t,m),g,0,'hyp',ga(m,d,g))]))))
lemma('dvd_reduced_factor',[m,d,g,q,x],[lt(0,m),G(m,d,g),divmod,multiple],dvd(q,x),
  unscaleDvd(g,q,x,change(t=>dvd(t,mul(g,x)),m,mg,sym(id),swapD(m,x,g,scaled)),nonzero))
lemma('mod_eq_cancel_gcd',[m,a,b,d,g,q],
  [lt(0,m),M(m,lhsMul,rhsMul),G(m,d,g),divmod],M(q,a,b),
  apply('mod_eq_reduced',[m,a,b,d,q],['hyp',gen(x,intro(apply('dvd_reduced_factor',[m,d,g,q,x])))]))
lemma('mod_eq_cancel_coprime',[m,a,b,d],[C(m,d),M(m,lhsMul,rhsMul)],M(m,a,b),
  apply('mod_eq_reduced',[m,a,b,d,m],['hyp',gen(x,intro(cancelCoprime(m,x,d,swapD(m,d,x))))]))

const target=every([g,q],impl(G(m,d,g),divmod,M(q,a,b)))
const gcdOne=all(g,imp(G(m,d,g),eq(g,1)))
const coprime=useG(m,d,g,reverse(C(m,d),eq(g,1),apply('coprime_iff_gcd_one',[m,d,g]),
  invoke([u],[G(m,d,u)],eq(u,1),[g])))
for(const side of ['left','right']){
  const f=(d,a)=>side==='left'?mul(d,a):mul(a,d)
  const lhs=f(d,a),rhs=f(d,b)
  const unflip=(r,e)=>changeM(m,lhsMul,rhsMul,lhs,r,e)
  for(const variant of [false,true]){
    const terms=variant?[m,a,b,d,e]:[m,a,b,d]
    const given=variant?[lt(0,m),M(m,d,e),M(m,lhs,f(e,b))]:[lt(0,m),M(m,lhs,rhs)]
    const corrected=variant?
      mtrans(m,lhs,f(e,b),rhs,'hyp',apply('nat_mod_eq_mul_'+(side==='left'?'right':'left'),
        [m,e,d,b],[msym(m,d,e)])):'hyp'
    lemma('nat_mod_eq_cancel_'+side+'_div_gcd'+(variant?'_prime':''),terms,given,target,
      gens([g,q],intros(2,apply('mod_eq_cancel_gcd',[m,a,b,d,g,q],['hyp',unflip(rhs,corrected)]))))
  }
  lemma('nat_mod_eq_cancel_'+side+'_of_coprime',[m,a,b,d],[gcdOne,M(m,lhs,rhs)],M(m,a,b),
    apply('mod_eq_cancel_coprime',[m,a,b,d],[coprime,unflip(rhs)]))
}
