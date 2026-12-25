import {vars,s,add,mul,eq,lt,le,impl,conj,every,ex,gens,intros,pack,both,unpack,obtain,
  obtainAll,witness,witnesses,via,sym,rw,lemma,apply,use} from './calculus.mjs'
import {refl,trans,times,convert,timesLt} from './order.mjs'
import {quotient as Q,sub,factorial as F,choose as B,multichoose as MC,ascFactorial as A,
  descFactorial as Dn} from './graphs.mjs'
import {divides as dvd} from './sequence.mjs'
import {readFact,sameFact} from './recursion.mjs'
import {inc} from './log-division.mjs'
import {factPos} from './fact.mjs'
import {sameChoose,choosePos} from './choose.mjs'
import {readChoose} from './pascal.mjs'
import {readMulti,sameMulti,exactSub} from './multichoose.mjs'

const [n,k,z,t,f,y,q,x,u,w,r]=vars('input size first second orders choices quotient other packed picked row')

// A choice and an ordering of the chosen positions give the
// falling factorial. With repetition they give the rising one.
export const readAsc=(n,k,x,body)=>obtain(x,A(n,k,x),use('asc_factorial_total',n,k),body)
export const readDesc=(n,k,x,body)=>obtain(x,Dn(n,k,x),use('desc_factorial_total',n,k),body)
export const sameAsc=(n,k,x,y,h,e)=>apply('asc_factorial_unique',[n,k,x,y],[h,e])
export const sameDesc=(n,k,x,y,h,e)=>apply('desc_factorial_unique',[n,k,x,y],[h,e])
export const ascValue=(n,k,z,f,y,h,e,g)=>apply('asc_factorial_product',[n,k,z,f,y],[h,e,g])
export const descValue=(n,k,z,f,y,h,e,g)=>apply('nat_desc_factorial_eq_factorial_mul_choose',[n,k,z,f,y],[h,e,g])
export const orderedWitness=(f,y,p,h,e='rfl')=>witnesses([f,y],pack(p,h,e))
export const exactDivide=(n,d,x,q,positive,e,h)=>apply('quotient_unique',[n,d,x,q],[
  apply('division_quotient',[n,d,x,0],[both(positive,via(mul(d,x),'ring',e))]),h])

const product=mul(f,y)
for(const [tag,op,pick,read,same,value] of [
  ['desc_factorial',Dn,B,readChoose,sameChoose,descValue],
  ['asc_factorial',A,MC,readMulti,sameMulti,ascValue]
]){
  const facts=[F(k,u),pick(n,k,w),eq(z,mul(u,w))]
  const take=body=>readFact(k,f,read(n,k,y,body))
  const raw=orderedWitness(f,y,'hyp','hyp')
  lemma(tag+'_total',[n,k],[],ex(z,op(n,k,z)),take(witness(product,raw)))
  const single=via(mul(u,w),'hyp',rw(u,f,sameFact(k,u,f),rw(w,y,same(n,k,w,y))))
  const key=op===Dn?'nat_desc_factorial_eq_factorial_mul_choose':'asc_factorial_product'
  lemma(key,[n,k,z,f,y],[op(n,k,z),F(k,f),pick(n,k,y)],eq(z,product),
    obtainAll([u,w],conj(...facts),'hyp',unpack(facts,'hyp',single)))
  lemma(tag+'_unique',[n,k,z,t],[op(n,k,z),op(n,k,t)],eq(z,t),
    take(via(product,value(n,k,z,f,y),sym(value(n,k,t,f,y)))))
  lemma('nat_factorial_dvd_'+tag,[n,k,f,z],[F(k,f),op(n,k,z)],dvd(f,z),
    read(n,k,y,witness(y,sym(value(n,k,z,f,y)))))
}

export const multiWitness=(r,d,p)=>witness(r,both(d,p))
export const atSum=(n,k,y,h)=>multiWitness(add(n,k),exactSub(add(inc(n),k),1,add(n,k)),h)
const sum=add(n,k),start=inc(n)
const selected=ascValue(start,k,z,f,y,'hyp','hyp',atSum(n,k,y,'hyp'))
lemma('nat_asc_factorial_eq_factorial_mul_choose',[n,k,z,f,y],
  [A(start,k,z),F(k,f),B(sum,k,y)],eq(z,product),selected)
const atRow=ascValue(n,k,z,f,y,'hyp','hyp',multiWitness(r,'hyp','hyp'))
lemma('nat_asc_factorial_eq_factorial_mul_choose_prime',[n,k,z,f,r,y],
  [A(n,k,z),F(k,f),sub(sum,1,r),B(r,k,y)],eq(z,product),atRow)

const divided=[F(k,f),Q(z,f,q)]
const value=d=>exactDivide(z,f,y,q,factPos(k,f),sym(d))
lemma('nat_choose_eq_desc_factorial_div_factorial',[n,k,y,z,f,q],
  [B(n,k,y),Dn(n,k,z),...divided],eq(y,q),value(descValue(n,k,z,f,y)))
lemma('nat_choose_eq_asc_factorial_div_factorial',[n,k,y,z,f,q],
  [B(sum,k,y),A(start,k,z),...divided],eq(y,q),value(selected))
lemma('nat_choose_eq_asc_factorial_div_factorial_prime',[n,k,r,y,z,f,q],
  [sub(sum,1,r),B(r,k,y),A(n,k,z),...divided],eq(y,q),value(atRow))

const growth=descValue(n,k,z,f,x)
const weak=convert(x,z,mul(1,x),mul(f,x),times(1,f,x,x,factPos(k,f),refl(x)),'ring',sym(growth))
lemma('nat_choose_le_desc_factorial',[n,k,x,z],[B(n,k,x),Dn(n,k,z)],le(x,z),readFact(k,f,weak))
const kLe=apply('nat_self_le_factorial',[k,f])
const stronger=timesLt(1,f,x,x,trans(2,k,f,'hyp',kLe),choosePos(n,k,x),refl(x))
const strictGrowth=convert(s(x),z,s(mul(1,x)),mul(f,x),stronger,'ring',sym(growth))
lemma('nat_choose_lt_desc_factorial',[n,k],[le(2,k),le(k,n)],every([x,z],impl(B(n,k,x),Dn(n,k,z),lt(x,z))),
  gens([x,z],intros(2,readFact(k,f,strictGrowth))))
