import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,
  intro,intros,mp,ap,pack,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,
  via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr} from './calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,prev,succLe,opposite,conflict,strict,ne,
  ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelLt,cancelMulLt,
  posSucc,posPred,posMul} from './order.mjs'
import {modEq as M,sub,remainder as R,division as D,quotient as Q,even,odd} from './graphs.mjs'
import {divides as dvd,either} from './sequence.mjs'
import {pos,iff,factor,forward,reverse,contradict,dvdLE} from './divisibility.mjs'
import {subEq,subZero} from './truncated.mjs'
import {mtrans,msym,changeM,sameMod} from './modular.mjs'
import {identity,readQ,readR,sameRemainder,remBound,residuesEqual} from './mod-order.mjs'

const [a,b,x,y,z,p,q,r,k,u,w,t]=vars('a b result y z quotientA quotientB residue half first second temporary')
export const remIs=(a,m,n)=>{
  const i=v('residue')
  return all(i,imp(R(a,m,i),eq(i,n)))
}
export const readRem=(a,m,n,r,d,h)=>{
  const i=v('residue')
  return invoke([i],[R(a,m,i)],eq(i,n),[r],[h],d)
}
const small=(m,n)=>witness(m-n-1)
export const toMod=(a,m,n,d)=>{
  const i=v('residue')
  return readR(a,m,i,change(t=>M(m,a,t),i,n,readRem(a,m,n,i,d),
    msym(m,i,a,sameRemainder(a,m,i))))
}
export const fromMod=(a,m,n,d)=>apply('nat_mod_eq_of_mod_eq',[a,n,m],[d,small(m,n)])
export const oneMod=a=>remIs(a,2,1)
const one=small(2,1),zeroLt=posSucc(1)
const fst=toMod(a,2,1),snd=toMod(b,2,1)
const product=mul(a,b)
const productMod=changeM(2,product,1,product,mul(1,1),
  apply('nat_mod_eq_mul',[2,a,1,b,1],[fst,snd]))
lemma('nat_odd_mul_odd',[a,b],[oneMod(a),oneMod(b)],oneMod(product),fromMod(product,2,1,productMod))

const halves=add(mul(a,q),p)
const decompose=(a,p)=>{
  const i=v('residue')
  return readR(a,2,i,via(add(mul(2,p),i),congr(t,add(mul(2,p),t),1,i,
    sym(readRem(a,2,1,i))),identity(a,2,p,i)))
}
const twice=p=>add(mul(2,p),1)
const multiply=via(add(mul(a,mul(2,q)),twice(p)),'ring',add(mul(a,mul(2,q)),a),
  congr(t,add(mul(a,mul(2,q)),t),twice(p),a,decompose(a,p)),
  mul(a,twice(q)),'ring',congr(t,mul(a,t),twice(q),b,decompose(b,q)))
lemma('nat_odd_mul_odd_div_two',[a,b],[oneMod(a),oneMod(b)],
  every([x,q,p],impl(Q(product,2,x),Q(b,2,q),Q(a,2,p),eq(x,halves))),
  gens([x,q,p],intros(3,apply('quotient_unique',[product,2,x,halves],['hyp',
    apply('division_quotient',[product,2,halves,1],[both(one,multiply)])]))))

const reduce=(n,d)=>apply('nat_mod_eq_of_dvd',[2,4,a,n],[witness(2),d])
const down=n=>mtrans(2,a,n,1,reduce(n,toMod(a,4,n)),witnesses([0,(n-1)/2],'ring'))
lemma('nat_odd_of_mod_four_eq_one',[a],[remIs(a,4,1)],oneMod(a),fromMod(a,2,1,down(1)))
lemma('nat_odd_of_mod_four_eq_three',[a],[remIs(a,4,3)],oneMod(a),fromMod(a,2,1,down(3)))

const xOne=eq(x,1)
const isOne=apply('nat_mod_eq_eq_of_lt_of_lt',[2,x,1],['hyp','hyp',one])
const atLeast=apply('nat_mod_eq_add_le_of_lt',[2,1,x],[msym(2,x,1),notLt(x,2)])
const isThree=eqLE(x,3,unsucc(x,3,remBound(a,4,x,posSucc(3))),change(t=>le(t,x),add(1,2),3,'ring',atLeast))
const liftMod=mtrans(2,x,a,1,apply('nat_mod_eq_of_dvd',[2,4,x,a],[witness(2),sameRemainder(a,4,x)]),fst)
const first=remIs(a,4,1),third=remIs(a,4,3)
const oneOrThree=either(first,third)
const asOne=fromMod(a,4,1,change(t=>M(4,a,t),x,1,isOne,msym(4,x,a,sameRemainder(a,4,x))))
const proveThree=gen(x,intro(have(M(2,x,1),liftMod,cases(eq(x,3),lt(x,2),
  contradict(first,'hyp',asOne),isThree))))
lemma('nat_odd_mod_four_iff',[a],[],iff(oneMod(a),oneOrThree),
  both(intro(intro(proveThree)),intro(cases(oneMod(a),first,
    apply('nat_odd_of_mod_four_eq_one',[a]),
    apply('nat_odd_of_mod_four_eq_three',[a],[mp(neg(first),'hyp')])))))
