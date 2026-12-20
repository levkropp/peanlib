import {vars,s,add,mul,eq,lt,le,neg,imp,impl,all,every,exists,ex,left,right,unpack,obtain,
  witnesses,via,sym,lemma,apply,use,invoke,cases,congr} from './calculus.mjs'
import {refl,fromEq,plus,times,leLt,convert,change,unsucc} from './order.mjs'
import {gcd as G,modEq as M,pred} from './graphs.mjs'
import {divides as dvd} from './sequence.mjs'
import {pos,factor,forward} from './divisibility.mjs'
import {subEq} from './truncated.mjs'
import {readSub} from './log-division.mjs'
import {useG} from './euclid.mjs'
import {residueSolution} from './congruence.mjs'

const [a,b,c,d,e,g,p,q,i,j,t]=vars('a b c left right gcd predA predB first second variable')
const product=mul(p,q),ad=mul(a,d),aq=mul(a,q),cb=add(c,b)
const ea=subEq(a,1,p,pos(a)),eb=subEq(b,1,q,pos(b))
const small=unsucc(d,q,change(k=>lt(d,k),b,s(q),via(add(1,q),sym(eb),'ring'),'hyp'))
const step=via(s(mul(add(1,p),q)),['congrS',congr(t,mul(t,q),a,add(1,p),sym(ea))],'ring')
const finish=convert(s(aq),cb,add(product,add(1,q)),cb,
  plus(product,c,add(1,q),b,'hyp',fromEq(add(1,q),b,eb)),step,'rfl')
lemma('frobenius_bound',[a,b,c,d,p,q],
  [neg(eq(a,0)),neg(eq(b,0)),pred(a,p),pred(b,q),le(product,c),lt(d,b)],lt(ad,cb),
  leLt(ad,aq,cb,times(a,a,d,q,refl(a),small),finish))

const goal=exists([d,e],eq(add(mul(d,a),mul(e,b)),c))
const common=all(g,imp(G(a,b,g),dvd(g,c)))
const bound=every([p,q],impl(pred(a,p),pred(b,q),le(product,c)))
const divides=(x,h)=>invoke([i],[G(a,b,i)],dvd(i,c),[x],[h])
const zeroA=factor(b,c,e,witnesses([0,e],via(mul(b,e),'ring','hyp')),
  divides(b,change(k=>G(k,b,b),0,a,sym(),use('gcd_zero_left',b))))
const zeroB=factor(a,c,d,witnesses([d,0],via(mul(a,d),'ring','hyp')),
  divides(a,change(k=>G(a,k,a),0,b,sym(),use('gcd_zero_right',a))))
const upper=readSub(a,1,p,readSub(b,1,q,
  apply('frobenius_bound',[a,b,c,d,p,q],['hyp','hyp','hyp','hyp',
    invoke([i,j],[pred(a,i),pred(b,j)],le(mul(i,j),c),[p,q])])))
const lower=apply('nat_mod_eq_le_of_lt_add',[b,ad,c],['hyp',upper])
const expanded=eq(c,add(ad,mul(b,e)))
const other=forward(M(b,ad,c),ex(e,expanded),apply('nat_mod_eq_iff_exists_eq_add',[b,ad,c],[lower]))
const combine=obtain(e,expanded,other,witnesses([d,e],via(add(ad,mul(b,e)),'ring',sym())))
const solve=useG(a,b,g,obtain(d,residueSolution(a,b,c,d),
  apply('solve_linear_congruence',[a,b,g,c],['hyp',divides(g),pos(b)]),
  unpack([lt(d,b),M(b,ad,c)],'hyp',combine)))
lemma('nat_frobenius',[a,b,c],[common,bound],goal,
  cases(goal,eq(a,0),zeroA,cases(goal,eq(b,0),zeroB,solve)))
