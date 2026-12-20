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

const [a,b,c,d,k,u,w,x,t,m]=vars('a b c d divisor u w result temporary modulus')
lemma('coprime_symm',[a,b],[C(a,b)],C(b,a),
  gen(d,intros(2,commonOne(a,b,d))))
export const flipC=(a,b,p)=>apply('coprime_symm',[a,b],[p])
lemma('nat_eq_one_of_dvd_coprimes',[a,b,d],[C(a,b),dvd(d,a),dvd(d,b)],eq(d,1),
  commonOne(a,b,d))
lemma('coprime_of_mod_eq',[m,a,b],[M(m,a,b),C(a,m)],C(b,m),
  gen(d,intros(2,commonOne(a,m,d,congruentDvd(m,b,a,d,msym(m,a,b))))))
export const moveC=(m,a,b,e,p)=>apply('coprime_of_mod_eq',[m,a,b],[e,p])
// The side is the argument that varies. The other is the modulus.
const rel=(side,m,a)=>side==='left'?C(a,m):C(m,a)
const move=(side,m,a,b,p,e)=>side==='left'?moveC(m,a,b,e,p):
  flipC(b,m,moveC(m,a,b,e,flipC(m,a,p)))
for(const side of ['left','right']){
  lemma('mod_eq_coprime_'+side,[m,a,b],[M(m,a,b)],iff(rel(side,m,a),rel(side,m,b)),
    both(intro(move(side,m,a,b)),intro(move(side,m,b,a,'hyp',msym(m,a,b)))))
}
export const cChange=(side,m,a,b,h)=>apply('mod_eq_coprime_'+side,[m,a,b],[h])
const sum=add(a,b)
const reduce=(id,side,m,x,y,n=1)=>lemma('nat_coprime_'+id,n===1?[a,b]:[a,b,c],[],
  iff(rel(side,m,x),rel(side,m,y)),cChange(side,m,x,y,witnesses([0,n],'ring')))
reduce('add_self_right','right',a,add(b,a),b)
reduce('self_add_right','right',a,sum,b)
reduce('add_self_left','left',b,sum,a)
reduce('self_add_left','left',a,sum,b)
for(const side of ['left','right']){
  const [m,x]=side==='left'?[b,a]:[a,b]
  for(const [factor,term] of [['right',mul(c,m)],['left',mul(m,c)]]){
    reduce('add_mul_'+factor+'_'+side,side,m,add(x,term),x,c)
    reduce('mul_'+factor+'_add_'+side,side,m,add(term,x),x,c)
  }
}
const args=[a,b,c]
const remove=(id,side,m,n,a,fn)=>{
  const total=fn(n)
  lemma('nat_'+id,[...args],[dvd(m,n)],iff(rel(side,m,total),rel(side,m,a)),
    factor(m,n,k,cChange(side,m,total,a,change(t=>M(m,fn(t),a),mul(m,k),n,'hyp',
      witnesses([0,k],'ring')))))
}
remove('add_coprime_iff_left','left',c,b,a,t=>add(a,t))
remove('add_coprime_iff_right','left',c,a,b,t=>add(t,b))
remove('coprime_add_iff_left','right',a,c,b,t=>add(b,t))
remove('coprime_add_iff_right','right',a,b,c,t=>add(t,c))
lemma('nat_coprime_of_dvd_left',[a,b,c],[dvd(a,b),C(b,c)],C(a,c),
  gen(k,intros(2,commonOne(b,c,k,dividesThrough(k,a,b)))))
lemma('nat_coprime_of_dvd_right',[a,b,c],[dvd(b,c),C(a,c)],C(a,b),
  gen(k,intros(2,commonOne(a,c,k,'hyp',dividesThrough(k,b,c)))))
lemma('nat_coprime_of_dvd',[a,b,c,d],[dvd(a,b),dvd(c,d),C(b,d)],C(a,c),
  gen(k,intros(2,commonOne(b,d,k,dividesThrough(k,a,b),dividesThrough(k,c,d)))))
lemma('nat_coprime_of_mul_mod_eq_one',[a,b,c],[M(c,mul(b,a),1)],C(b,c),
  gen(k,intros(2,apply('dvd_one',[k],[congruentDvd(c,mul(b,a),1,k,'hyp','hyp',
    apply('rp_dvd_mul',[k,b,a]))]))))

// In a + x = b, either summand has the same common divisors with b.
const other=(id,input,output,drop)=>lemma('coprime_of_gap_'+id,[a,b,x],
  [eq(add(a,x),b),C(input,b)],C(output,b),gen(k,intros(2,commonOne(input,b,k,
    apply('dvd_remove_'+drop,[k,a,x],['hyp',change(t=>dvd(k,t),b,add(a,x),sym(),'hyp')])))))
other('left',a,x,'right')
other('right',x,a,'left')
for(const side of ['left','right']){
  for(const self of [false,true]){
    const [m,z]=self?[b,a]:[a,b]
    const pred=t=>rel(side,m,t)
    const pr=all(x,imp(sub(b,a,x),pred(x)))
    const lifted=invoke([u],[sub(b,a,u)],pred(u),[x])
    const reducing=witnesses([1,0],via(add(a,x),'ring',b,subEq(b,a,x),'ring'))
    const useGap=(from,d)=>apply('coprime_of_gap_'+(from===a?'left':'right'),[a,b,x],
      ['hyp',side==='left'?d:flipC(b,from,d)])
    const swap=(from,to,d)=>{
      const step=useGap(from,d)
      return have(eq(add(a,x),b),subEq(b,a,x),side==='left'?step:flipC(to,b,step))
    }
    const lr=self?swap(x,a,lifted):move(side,m,x,z,lifted,reducing)
    const rl=self?swap(a,x,'hyp'):move(side,m,z,x,'hyp',msym(m,x,z,reducing))
    lemma('nat_coprime_'+(self?'self_sub_':'sub_self_')+side,[a,b],[le(a,b)],
      iff(pr,pred(z)),both(intro(obtain(x,sub(b,a,x),use('sub_total',b,a),lr)),
        intro(gen(x,intro(rl)))))
  }
}
lemma('nat_not_coprime_zero_zero',[],[],neg(C(0,0)),
  intro(mp(eq(0,1),ne(0,1,posSucc(0)),commonOne(0,0,0,selfDvd(0),selfDvd(0)))))
const top=imp('bot','bot')
lemma('nat_coprime_one_left_iff',[a],[],iff(C(1,a),top),
  both(intro(intro('hyp')),intro(gen(d,intros(2,apply('dvd_one',[d]))))))
lemma('nat_coprime_one_right_iff',[a],[],iff(C(a,1),top),
  both(intro(intro('hyp')),intro(gen(d,intros(2,apply('dvd_one',[d]))))))

const alt=and(eq(a,0),eq(b,1)),otherAlt=and(eq(a,1),eq(b,0))
const leftZero=both('hyp',commonOne(a,b,b,change(t=>dvd(b,t),0,a,sym(),dvdZero(b)),selfDvd(b)))
const rightZero=both(commonOne(a,b,a,selfDvd(a),change(t=>dvd(a,t),0,b,sym(),dvdZero(a))),'hyp')
const zeroOrZero=absurd(mp(eq(0,mul(a,b)),ne(0,mul(a,b),posMul(a,b,pos(a),pos(b))),sym()))
lemma('nat_coprime_eq_of_mul_eq_zero',[a,b],[C(a,b),eq(mul(a,b),0)],either(alt,otherAlt),
  intro(cases(otherAlt,eq(a,0),contradict(alt,'hyp',leftZero),cases(otherAlt,eq(b,0),rightZero,zeroOrZero))))
