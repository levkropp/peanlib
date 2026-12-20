import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,
  intro,intros,mp,ap,pack,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,
  via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr} from './calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,prev,succLe,opposite,conflict,strict,ne,
  ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelLt,cancelMulLt,
  posSucc,posPred,posMul} from './order.mjs'
import {divides as dvd,either} from './sequence.mjs'
import {leMul} from './adjust.mjs'
import {sub} from './graphs.mjs'
import {subEq,subZero} from './truncated.mjs'

export const iff=(a,b)=>['iff',a,b]
export const forward=(a,b,h='hyp',x='hyp')=>mp(a,left(imp(b,a),h),x)
export const reverse=(a,b,h='hyp',x='hyp')=>mp(b,right(imp(a,b),h),x)
export const pos=(x,d='hyp')=>strict(0,x,zero(x),intro(mp(eq(x,0),d,sym())))
export const contradict=(p,negative='hyp',positive='hyp')=>absurd(mp(p,negative,positive))
export const byEq=(a,b,p='hyp')=>change(t=>dvd(a,t),a,b,p,use('divides_self',a))
export const addCan=(a,b,c,p='hyp')=>mp(eq(add(c,a),add(c,b)),use('add_left_cancel',a,b,c),p)
export const addRightCan=(a,b,c,p='hyp')=>mp(eq(add(a,c),add(b,c)),use('add_right_cancel',a,b,c),p)

const [a,b,c,d,u,w,k,t,n,m]=vars('a b c divisor leftFactor rightFactor gap temporary n m')
export const factor=(d,a,u,body,proof='hyp')=>obtain(u,eq(mul(d,u),a),proof,body)
lemma('dvd_zero_left',[b],[dvd(0,b)],eq(b,0),
  factor(0,b,u,via(mul(0,u),sym(),use('zero_mul',u))))
lemma('dvd_of_eq',[a,b],[eq(a,b)],dvd(a,b),byEq(a,b))
lemma('dvd_trans',[a,b,c],[dvd(a,b),dvd(b,c)],dvd(a,c),
  factor(a,b,u,factor(b,c,w,witness(mul(u,w),
    via(mul(mul(a,u),w),sym(use('mul_assoc',a,u,w)),mul(b,w),congr(t,mul(t,w),mul(a,u),b),'hyp')))))
lemma('dvd_add',[d,a,b],[dvd(d,a),dvd(d,b)],dvd(d,add(a,b)),
  factor(d,a,u,factor(d,b,w,witness(add(u,w),
    via(add(mul(d,u),mul(d,w)),use('mul_add',d,u,w),
      add(a,mul(d,w)),congr(t,add(t,mul(d,w)),mul(d,u),a),
      congr(t,add(a,t),mul(d,w),b))))))
lemma('dvd_le',[d,a],[dvd(d,a),neg(eq(a,0))],le(d,a),
  factor(d,a,u,have(neg(eq(u,0)),intro(mp(eq(a,0),'hyp',
    via(mul(d,u),sym(),mul(d,0),congr(t,mul(d,t),u,0),['mul0',d]))),
    trans(d,mul(d,u),a,leMul(d,u,pos(u)),fromEq(mul(d,u),a,'hyp')))))
export const dvdLE=(d,a,p,q)=>apply('dvd_le',[d,a],[p,q])
const byZero=(x,y)=>have(eq(y,0),apply('dvd_zero_left',[y],[change(t=>dvd(t,y),x,0,'hyp','hyp')]),via(0,'hyp',sym()))
lemma('dvd_antisymm',[a,b],[dvd(a,b),dvd(b,a)],eq(a,b),
  cases(eq(a,b),eq(a,0),byZero(a,b),
    cases(eq(a,b),eq(b,0),sym(byZero(b,a)),eqLE(a,b,dvdLE(a,b),dvdLE(b,a)))))
lemma('dvd_one',[d],[dvd(d,1)],eq(d,1),apply('dvd_antisymm',[d,1],['hyp',use('one_divides',d)]))

const U=mul(d,u),W=mul(d,w)
const next=gap(k,u,w,witness(k,addCan(mul(d,k),b,a,
  via(add(U,mul(d,k)),congr(t,add(t,mul(d,k)),a,U,sym()),
    mul(d,add(u,k)),sym(use('mul_add',d,u,k)),W,congr(t,mul(d,t),add(u,k),w),'hyp'))))
const noGap=have(le(add(a,b),a),
  convert(add(a,b),a,W,U,times(d,d,w,u,refl(d),opposite(u,w)),sym(),'hyp'),
  have(eq(b,0),apply('rp_zero_equal',[b],[cancel(b,0,a,
    convert(add(b,a),add(0,a),add(a,b),a,'hyp'))]),
    change(t=>dvd(d,t),0,b,sym(),use('divides_zero',d))))
lemma('dvd_remove_left',[d,a,b],[dvd(d,a),dvd(d,add(a,b))],dvd(d,b),
  factor(d,a,u,factor(d,add(a,b),w,cases(dvd(d,b),le(u,w),next,noGap))))
lemma('dvd_remove_right',[d,a,b],[dvd(d,b),dvd(d,add(a,b))],dvd(d,a),
  apply('dvd_remove_left',[d,b,a],['hyp',
    change(t=>dvd(d,t),add(a,b),add(b,a),use('add_comm',a,b),'hyp')]))
lemma('dvd_sub',[d,a,b,c],[dvd(d,a),dvd(d,b),sub(a,b,c)],dvd(d,c),
  cases(dvd(d,c),le(a,b),
    change(t=>dvd(d,t),0,c,sym(subZero(a,b,c)),use('divides_zero',d)),
    apply('dvd_remove_left',[d,b,c],['hyp',change(t=>dvd(d,t),a,add(b,c),sym(subEq(a,b,c,opposite(a,b))),'hyp')])))

lemma('nat_mul_def',[m,n],[],eq(mul(m,n),mul(m,n)),'rfl')
const above=(k,p)=>strict(k,n,p,intro(mp(eq(n,k),'hyp',sym())))
lemma('nat_two_lt_of_ne',[n],[neg(eq(n,0)),neg(eq(n,1)),neg(eq(n,2))],lt(2,n),
  above(2,above(1,pos(n))))
const X=mul(2,m),Y=mul(2,n),Z=add(Y,1),H=eq(X,Z)
lemma('nat_two_mul_ne_two_mul_add_one',[n,m],[],neg(H),intro(cases('bot',le(m,n),
  conflict(Y,Y,trans(s(Y),X,Y,fromEq(s(Y),X,via(Z,'ring',sym())),times(2,2,m,n,refl(2))),refl(Y)),
  conflict(Z,Z,convert(s(Z),Z,mul(2,s(n)),X,times(2,2,s(n),m,refl(2),notLe(m,n)),'ring','hyp'),refl(Z)))))
lemma('nat_not_two_dvd_bit1',[n],[],neg(dvd(2,Z)),
  intro(factor(2,Z,m,mp(H,use('nat_two_mul_ne_two_mul_add_one',n,m)))))

lemma('nat_dvd_add_self_left',[a,b],[],iff(dvd(a,add(a,b)),dvd(a,b)),
  both(intro(apply('dvd_remove_left',[a,a,b],[use('divides_self',a)])),
    intro(apply('dvd_add',[a,a,b],[use('divides_self',a)]))))
lemma('nat_dvd_add_self_right',[a,b],[],iff(dvd(a,add(b,a)),dvd(a,b)),
  both(intro(apply('dvd_remove_right',[a,b,a],[use('divides_self',a)])),
    intro(apply('dvd_add',[a,b,a],['hyp',use('divides_self',a)]))))
for(const [side,F] of [['right',(a,c)=>dvd(a,c)],['left',(a,c)=>dvd(c,a)]]){
  const bothAt=(p,q)=>iff(F(a,p),F(b,q))
  const instantiate=u=>spec(c,bothAt(c,c),u)
  const first=forward(F(a,a),F(b,a),instantiate(a),use('divides_self',a))
  const second=reverse(F(a,b),F(b,b),instantiate(b),use('divides_self',b))
  const ds=side==='left'?[first,second]:[second,first]
  lemma('nat_dvd_'+side+'_iff_eq',[a,b],[],iff(all(c,bothAt(c,c)),eq(a,b)),
    both(intro(apply('dvd_antisymm',[a,b],ds)),
      intro(gen(c,both(intro(change(t=>F(t,c),a,b,'hyp','hyp')),
        intro(change(t=>F(t,c),b,a,sym(),'hyp')))))))
}

const cut=(x,y)=>all(c,imp(sub(x,y,c),dvd(a,c)))
const read=(x,y,z,p='hyp')=>mp(sub(x,y,z),spec(k,imp(sub(x,y,k),dvd(a,k)),z),p)
const diffSmaller=have(le(b,a),opposite(a,b),have(eq(add(b,c),a),subEq(a,b,c),
  have(lt(c,a),convert(s(c),a,add(1,c),add(b,c),plus(1,b,c,c,pos(b),refl(c)),'ring','hyp'),
    have(neg(eq(c,0)),intro(mp(le(a,b),'hyp',fromEq(a,b,
      via(add(b,c),sym(),add(b,0),congr(t,add(b,t),c,0),['add0',b])))),
      conflict(c,a,'hyp',dvdLE(a,c,read(a,b,c)))))))
lemma('nat_dvd_sub_self_left',[a,b],[],iff(cut(a,b),either(eq(b,0),le(a,b))),
  both(intros(2,['dne',intro(obtain(c,sub(a,b,c),use('sub_total',a,b),diffSmaller))]),
    intro(gen(c,intro(cases(dvd(a,c),eq(b,0),
      byEq(a,c,sym(apply('sub_zero',[a,c],[change(t=>sub(a,t,c),b,0,'hyp','hyp')]))),
      change(t=>dvd(a,t),0,c,sym(subZero(a,b,c,mp(neg(eq(b,0)),'hyp'))),use('divides_zero',a))))))))
const recover=have(dvd(a,c),read(b,a,c),
  mp(dvd(a,b),'hyp',change(t=>dvd(a,t),add(a,c),b,subEq(b,a,c,opposite(b,a)),
    apply('dvd_add',[a,a,c],[use('divides_self',a)]))))
lemma('nat_dvd_sub_self_right',[a,b],[],iff(cut(b,a),either(dvd(a,b),le(b,a))),
  both(intros(2,['dne',intro(obtain(c,sub(b,a,c),use('sub_total',b,a),recover))]),
    intro(gen(c,intro(cases(dvd(a,c),dvd(a,b),apply('dvd_sub',[a,b,a,c],['hyp',use('divides_self',a)]),
      change(t=>dvd(a,t),0,c,sym(subZero(b,a,c,mp(neg(dvd(a,b)),'hyp'))),use('divides_zero',a))))))))
