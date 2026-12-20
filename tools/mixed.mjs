import {vars,s,add,mul,eq,lt,le,neg,imp,impl,all,every,gen,gens,intro,intros,mp,both,
  witness,via,sym,lemma,apply,use,invoke,cases} from './calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,conflict,strict,ltLe,leLt,weaken,convert,change,
  notLt,unsucc,plusLt,timesLt,cancelLt,posMul} from './order.mjs'
import {coprime as C,remainder as R,quotient as Q,sub,sqrt} from './graphs.mjs'
import {divides as dvd,either} from './sequence.mjs'
import {pos,iff} from './divisibility.mjs'
import {readR,sameRemainder} from './mod-order.mjs'
import {subEq} from './truncated.mjs'
import {inc} from './log-division.mjs'
import {sameDivisors} from './euclid.mjs'
import {cancelCoprime} from './scaling.mjs'
import {flipC,moveC} from './coprime.mjs'
import {msym} from './modular.mjs'
import {toQuot,upperQ} from './division.mjs'

const [a,b,c,d,e,f,r,q,w,x,y]=vars('a b c d e f root quotient second value other')
const eqNext=eq(a,s(b))
lemma('nat_le_succ_iff_eq_or_le',[a,b],[],iff(le(a,s(b)),either(eqNext,le(a,b))),
  both(intros(2,unsucc(a,b,strict(a,s(b)))),
    intro(cases(le(a,s(b)),eqNext,fromEq(a,s(b),'hyp'),
      trans(a,b,s(b),mp(neg(eqNext),'hyp'),use('le_succ',b))))))

// Once b² ≤ a, increasing the minuend makes the truncated difference strict.
const right=add(w,2)
const bound=t=>apply('le_sqrt_of_square_le',[a,b,t],[notLt(a,mul(b,b))])
const leftStep=via(add(b,x),'ring',subEq(r,b,x,bound(r)))
const rightStep=via(add(b,y),sym(subEq(right,b,y,
  trans(b,w,right,bound(w),witness(2,'rfl')))),'ring')
lemma('nat_min_fac_lemma',[a,b],[neg(lt(a,mul(b,b)))],
  every([r,x,w,y],impl(sqrt(a,r),sub(r,b,x),sqrt(a,w),sub(right,b,y),lt(x,y))),
  gens([r,x,w,y],intros(4,cancelLt(x,y,b,convert(s(add(x,b)),add(y,b),s(r),right,
    change(t=>lt(t,right),w,r,apply('sqrt_unique',[a,w,r]),witness(1)),
    ['congrS',leftStep],rightStep)))))

const positive=leLt(0,1,a,zero(1))
lemma('pell_asq_pos',[a],[lt(1,a)],lt(0,mul(a,a)),posMul(a,a,positive,positive))

const remC=all(r,imp(R(a,b,r),C(r,b)))
lemma('zmod_coprime_mod_iff_coprime',[a,b],[],iff(remC,C(a,b)),
  both(intro(readR(a,b,x,moveC(b,x,a,sameRemainder(a,b,x),invoke([r],[R(a,b,r)],C(r,b),[x])))),
    intro(gen(r,intro(moveC(b,a,r,msym(b,r,a,sameRemainder(a,b,r))))))))

lemma('freiman_mul_lt',[a,b,c],[neg(eq(b,0)),le(mul(b,a),c)],lt(a,inc(c)),
  leLt(a,c,inc(c),trans(a,mul(b,a),c,convert(a,mul(b,a),a,mul(a,b),
    apply('rp_le_mul_pos',[a,b],[pos(b)])),'hyp'),witness(0)))

const qpos=toQuot(a,b,q,1,convert(mul(b,1),a,b,a,'hyp'))
const double=mul(mul(2,b),q)
lemma('triangle_div_bound',[a,b],[lt(0,b),le(b,a)],all(q,imp(Q(a,b,q),lt(a,double))),
  gen(q,intro(ltLe(a,mul(b,s(q)),double,upperQ(a,b,q),
    convert(mul(b,s(q)),double,mul(b,add(q,1)),mul(b,add(q,q)),
      times(b,b,add(q,1),add(q,q),refl(b),plus(q,q,1,q,refl(q),qpos)))))))

const prod=mul(a,b),abc=mul(prod,c),bc=mul(b,c),ca=mul(c,a)
const sum=(a,b,c)=>add(add(a,b),c)
const total=sum(d,e,f),weights=sum(bc,ca,prod)
function weighted(k,x,p,q){
  const m=mul(p,q),l=mul(k,x)
  return {a:mul(l,m),b:mul(total,m),
    d:timesLt(l,total,m,m,'hyp',posMul(p,q,pos(p),pos(q)),refl(m))}
}
function combine(u,v){
  return {a:add(u.a,v.a),b:add(u.b,v.b),d:plusLt(u.a,u.b,v.a,v.b,u.d,weaken(v.a,v.b,v.d))}
}
const acc=[weighted(a,d,b,c),weighted(b,e,c,a),weighted(c,f,a,b)].reduce(combine)
lemma('weighted_sum_contradiction',[a,b,c,d,e,f],[
  neg(eq(a,0)),neg(eq(b,0)),neg(eq(c,0)),le(weights,abc),
  lt(mul(a,d),total),lt(mul(b,e),total),lt(mul(c,f),total)],'bot',
  conflict(acc.a,acc.b,acc.d,convert(acc.b,acc.a,mul(weights,total),mul(abc,total),
    times(weights,abc,total,total,'hyp',refl(total)))))

const cross=eq(mul(a,c),mul(b,d))
lemma('coprime_fraction_dvd',[a,b,c,d],[C(a,b),cross],dvd(a,d),
  cancelCoprime(a,d,b,witness(c,via(mul(b,d),'hyp','ring'))))
lemma('coprime_fraction_unique',[a,b,c,d],[C(a,b),C(c,d),cross],eq(a,d),
  sameDivisors(a,d,apply('coprime_fraction_dvd',[a,b,c,d]),
    apply('coprime_fraction_dvd',[d,c,b,a],
      [flipC(c,d),via(mul(b,d),'ring',mul(a,c),sym(),'ring')])))
