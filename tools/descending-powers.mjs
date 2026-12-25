import {vars,s,add,eq,lt,le,impl,every,gens,intro,intros,mp,obtain,witness,via,sym,rw,lemma,
  apply,use,cases,congr} from './calculus.mjs'
import {zero,fromEq,trans,leLt,convert,change,notLe,posPred} from './order.mjs'
import {sub,ascFactorial as A,descFactorial as Dn,power as P} from './graphs.mjs'
import {pos} from './divisibility.mjs'
import {subEq,subZero} from './truncated.mjs'
import {inc} from './log-division.mjs'
import {exactSub} from './multichoose.mjs'
import {readAsc,sameDesc} from './ordered-selections.mjs'
import {setPower} from './power.mjs'
import {fromA} from './ascending.mjs'
import {lowA,strictA} from './factorial-powers.mjs'

const [n,k,p,x,r,u,t]=vars('row size power product base previous other')
const sn=inc(n),at=[sub(sn,k,r),P(r,k,p),Dn(n,k,x)]

// For k ≤ n the least factor in the falling product is (n+1)-k.
// Rewrite it as a rising run from that base. An empty run still
// has product one.
const enough=trans(k,n,sn,'hyp',witness(1))
const total=subEq(sn,k,r,enough)
const positive=pos(r,intro(mp(lt(n,n),use('lt_irrefl',n),
  trans(s(n),k,n,fromEq(s(n),k,via(sn,'ring',add(k,r),sym(total),rw(r,0,'hyp')))))))
const sameRow=via(sn,'ring',add(k,r),sym(total),'ring')
const recover=readAsc(r,k,t,change(i=>A(r,k,i),t,x,
  sameDesc(n,k,t,x,fromA(r,k,t,n,'hyp',sameRow)),'hyp'))
lemma('desc_factorial_reverse',[n,k,r,x],[le(k,n),sub(sn,k,r),Dn(n,k,x)],A(r,k,x),recover)
const other=apply('desc_factorial_reverse',[n,k,r,x])

// If n < k then k is positive and the base is zero. Splitting
// these cases avoids assuming a positive factor beyond the row.
const vanishes=subZero(sn,k,r,convert(sn,k,s(n),k,notLe(k,n)))
const zeroBase=change(i=>P(i,k,p),r,0,vanishes,'hyp')
const zeroProduct=obtain(u,eq(k,s(u)),posPred(k,leLt(0,n,k,zero(n),notLe(k,n))),
  apply('power_zero_base',[u,p],[setPower(0,k,s(u),p,'hyp',zeroBase)]))
lemma('nat_pow_sub_le_desc_factorial',[n,k,r,p,x],at,le(p,x),
  cases(le(p,x),le(k,n),lowA(r,k,p,x,'hyp',other),
    change(i=>le(i,x),0,p,sym(zeroProduct),zero(x))))
lemma('desc_factorial_lower_strict',[n,k,r,p,x],[le(2,k),le(k,n),...at],lt(p,x),
  strictA(r,k,p,x,positive,'hyp','hyp',other))
lemma('nat_pow_sub_lt_desc_factorial',[n,k],[le(2,k),le(k,n)],
  every([r,p,x],impl(...at,lt(p,x))),gens([r,p,x],intros(3,
    apply('desc_factorial_lower_strict',[n,k,r,p,x]))))

const size=add(k,2),remaining=sub(n,inc(k),r)
const subK=subEq(n,inc(k),r,trans(inc(k),size,n,witness(1)))
const enlarged=via(inc(add(inc(k),r)),'ring',congr(t,inc(t),add(inc(k),r),n,subK))
lemma('nat_pow_sub_lt_desc_factorial_prime',[n,k],[le(size,n)],
  every([r,p,x],impl(remaining,P(r,size,p),Dn(n,size,x),lt(p,x))),gens([r,p,x],intros(3,
    apply('desc_factorial_lower_strict',[n,size,r,p,x],[witness(k),'hyp',exactSub(sn,size,r,enlarged)]))))
