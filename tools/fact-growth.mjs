import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,
  intro,intros,mp,ap,pack,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,
  via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr} from './calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,prev,succLe,opposite,conflict,strict,ne,
  ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelLt,cancelMulLt,
  posSucc,posPred,posMul} from './order.mjs'
import {power as P,factorial as F,modEq as M,sub,quotient as Q,remainder as R,even} from './graphs.mjs'
import {entry,divides as dvd,either} from './sequence.mjs'
import {readPower,readFact,samePower,sameFact} from './recursion.mjs'
import {pos,iff,factor,forward,reverse,contradict,dvdLE} from './divisibility.mjs'
import {subEq,subZero} from './truncated.mjs'
import {mulCancel} from './mod-cancel.mjs'
import {dividesThrough,selfDvd} from './euclid.mjs'
import {mulDivides,dividesMul,factorLeft,factorRight} from './scaling.mjs'
import {zeroFact,nextFact,stepFact,peelFact,setFact,factValue,factPos,factNz,powPos} from './fact.mjs'
import {factDvd,monoFact,strictFact} from './fact-order.mjs'

const [a,b,k,n,m,x,y,z,u,w,t,p,q,r]=vars(
  'a b gap n m value other result first second temporary p q r')
const inc=a=>add(a,1),unit=use('factorial_at_one')
const gtOne=(a,x,h,d)=>strictFact(1,a,1,x,posSucc(0),h,unit,d)
const aboveY=change(t=>lt(1,t),x,y,'hyp',gtOne(a,x))
const forceB=['dne',intro(conflict(1,y,aboveY,monoFact(b,1,y,1,notLt(1,b),'hyp',unit)))]
const tooSmall=notLt(b,a,intro(mp(eq(y,x),ne(y,x,strictFact(b,a,y,x,
  weaken(1,b,forceB))),sym())))
const tooBig=notLt(a,b,intro(mp(eq(x,y),ne(x,y,strictFact(a,b,x,y,weaken(1,a))))))
lemma('factorial_cancel_above_one',[a,b,x,y],[lt(1,a),F(a,x),F(b,y),eq(x,y)],eq(a,b),
  eqLE(a,b,tooSmall,tooBig))

const bothFacts=every([x,y],impl(F(b,x),F(a,y),eq(x,y)))
const bothValues=invoke([u,w],[F(b,u),F(a,w)],eq(u,w),[x,y])
const cancelB=apply('factorial_cancel_above_one',[b,a,x,y])
const cancelA=sym(apply('factorial_cancel_above_one',[a,b,y,x],
  [mp(neg(lt(1,b)),'hyp'),'hyp','hyp',sym()]))
const useEq=intro(gens([x,y],intros(2,sameFact(a,x,y,setFact(b,a,x,'hyp')))))
const readEq=d=>intro(readFact(b,x,readFact(a,y,have(eq(x,y),bothValues,d))))
lemma('nat_factorial_inj',[a,b],[lt(1,b)],iff(bothFacts,eq(b,a)),
  both(readEq(cancelB),useEq))
lemma('nat_factorial_inj_prime',[a,b],[either(lt(1,b),lt(1,a))],iff(bothFacts,eq(b,a)),
  both(readEq(cases(eq(b,a),lt(1,b),cancelB,cancelA)),useEq))

const positive=trans(1,3,a,witness(2))
const above=gtOne(n,y,unsucc(2,n,change(t=>le(3,t),a,s(n),'hyp','hyp')))
const gain=change(t=>lt(t,mul(y,s(n))),mul(1,s(n)),s(n),'ring',
  timesLt(1,y,s(n),s(n),above,posSucc(n),refl(s(n))))
const grow=change(t=>lt(t,x),s(n),a,sym(),
  change(t=>lt(s(n),t),mul(y,s(n)),x,via(mul(s(n),y),'ring',sym()),gain))
lemma('nat_lt_factorial_self',[a],[le(3,a)],all(x,imp(F(a,x),lt(a,x))),
  gen(x,intro(obtain(n,eq(a,s(n)),posPred(a,positive),
    peelFact(n,x,y,grow,setFact(a,s(n),x,'hyp'))))))

// Each step above zero gains at least one. From two on, it gains
// at least two, which makes the longer bound strict.
const e=add(k,b),end=mul(s(e),z)
const base=gen(y,intro(fromEq(add(0,x),y,via(x,'ring',
  sameFact(b,x,y,'hyp',setFact(add(0,b),b,y,'ring'))))))
const ih=invoke([u],[F(e,u)],le(add(k,x),u),[z])
const large=trans(1,b,e,'hyp',witness(k))
const single=apply('factorial_increase',[e,z],[large])
const up=convert(add(s(k),x),y,s(add(k,x)),end,
  trans(s(add(k,x)),s(z),end,succLe(add(k,x),z,ih),single),'ring',sym())
lemma('factorial_add_gain',[b,x],[lt(0,b),F(b,x)],
  every([k,y],imp(F(add(k,b),y),le(add(k,x),y))),
  induct(k,base,gen(y,intro(peelFact(e,y,z,up,setFact(add(s(k),b),s(e),y,'ring'))))))
const gainAt=(k,b,x,y,h,d,p)=>invoke([u,w],[F(add(u,b),w)],le(add(u,x),w),[k,y],[p],
  apply('factorial_add_gain',[b,x],[h,d]))
const double=convert(s(s(z)),mul(s(n),z),add(z,2),add(z,mul(n,z)),
  plus(z,z,2,mul(n,z),refl(z),trans(2,n,mul(n,z),'hyp',
    convert(n,mul(n,z),mul(n,1),mul(n,z),times(n,n,1,z,refl(n),factPos(n,z))))))
lemma('factorial_double_gain',[n,z],[le(2,n),F(n,z)],lt(s(z),mul(s(n),z)),double)
const aPos=trans(1,2,a,witness(1))
const kPos=unsucc(1,k,change(t=>le(2,t),a,s(k),'hyp','hyp'))
const large2=convert(2,e,add(1,1),e,plus(1,k,1,b,kPos))
const getEnd=via(add(s(k),b),congr(t,add(t,b),a,s(k)),'ring')
const strictUp=leLt(s(add(k,x)),s(z),end,succLe(add(k,x),z,gainAt(k,b,x,z)),
  apply('factorial_double_gain',[e,z],[large2]))
const transfer=via(add(s(k),x),'ring',congr(t,add(t,x),s(k),a,sym()))
const strictGain=change(t=>lt(t,y),s(add(k,x)),add(a,x),transfer,
  change(t=>lt(s(add(k,x)),t),end,y,sym(),strictUp))
lemma('factorial_large_gain',[a,b,x,y],[le(2,a),le(1,b),F(b,x),F(add(a,b),y)],lt(add(a,x),y),
  obtain(k,eq(a,s(k)),posPred(a,aPos),peelFact(e,y,z,strictGain,setFact(add(a,b),s(e),y,getEnd))))

for(const succ of [false,true]){
  const part=succ?inc(b):b
  const bound=succ?change(t=>lt(0,t),s(b),inc(b),'ring',posSucc(b)):'hyp'
  for(const strict of [true,false]){
    const target=succ&&strict?inc(add(a,b)):add(a,part)
    const useY=setFact(target,add(a,part),y,'ring')
    const rel=strict?lt:le
    const name='nat_add_factorial_'+(succ?'succ_':'')+(strict?'lt':'le')+'_factorial_add'+(succ?'_succ':'')
    const args=succ?[]:[le(1,b)]
    if(strict)args.unshift(le(2,a))
    const d=strict?apply('factorial_large_gain',[a,part,x,y],['hyp',bound,'hyp',useY]):
      gainAt(a,part,x,y,bound,'hyp',useY)
    lemma(name,[a,b],args,every([x,y],impl(F(part,x),F(target,y),rel(add(a,x),y))),
      gens([x,y],intros(2,d)))
  }
}
