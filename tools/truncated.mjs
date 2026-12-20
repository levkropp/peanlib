import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,
  intro,intros,mp,ap,pack,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,
  via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr} from './calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,prev,succLe,opposite,conflict,strict,ne,
  ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelLt,cancelMulLt,
  posSucc,posPred,posMul} from './order.mjs'
import {sub,minimum,maximum} from './graphs.mjs'

const [x,y,a,b,u]=vars('x y result other temporary')
export const subEq=(x,y,a,h,d)=>mp(le(y,x),left(imp(le(x,y),eq(a,0)),d),h)
export const subZero=(x,y,a,h,d)=>mp(le(x,y),right(imp(le(y,x),eq(add(y,a),x)),d),h)

lemma('sub_total',[x,y],[],ex(a,sub(x,y,a)),
  cases(ex(a,sub(x,y,a)),le(x,y),
    witness(0,both(intro(via(y,['add0',y],eqLE(y,x))),intro('rfl'))),
    gap(a,y,x,witness(a,both(intro('hyp'),intro(absurd(mp(le(x,y),'hyp'))))),opposite(x,y))))
lemma('sub_unique',[x,y,a,b],[sub(x,y,a),sub(x,y,b)],eq(a,b),
  cases(eq(a,b),le(x,y),
    via(0,subZero(x,y,a),sym(subZero(x,y,b))),
    mp(eq(add(y,a),add(y,b)),use('add_left_cancel',a,b,y),
      via(x,subEq(x,y,a,opposite(x,y)),sym(subEq(x,y,b,opposite(x,y)))))))
lemma('sub_add_cancel',[x,y,a],[sub(x,y,a),le(y,x)],eq(add(y,a),x),subEq(x,y,a))
lemma('sub_eq_zero',[x,y,a],[sub(x,y,a),le(x,y)],eq(a,0),subZero(x,y,a))
lemma('sub_self',[x,a],[sub(x,x,a)],eq(a,0),subZero(x,x,a,refl(x)))
lemma('sub_zero',[x,a],[sub(x,0,a)],eq(a,x),
  via(add(0,a),sym(use('zero_add',a)),subEq(x,0,a,zero(x))))
lemma('sub_le',[x,y,a],[sub(x,y,a)],le(a,x),
  cases(le(a,x),le(x,y),change(t=>le(t,x),0,a,sym(subZero(x,y,a)),zero(x)),
    witness(y,via(add(y,a),use('add_comm',a,y),subEq(x,y,a,opposite(x,y))))))
lemma('add_sub_cancel',[x,y,a],[sub(add(x,y),y,a)],eq(a,x),
  mp(eq(add(y,a),add(y,x)),use('add_left_cancel',a,x,y),
    via(add(x,y),subEq(add(x,y),y,a,witness(x)),use('add_comm',x,y))))
lemma('add_sub_cancel_left',[x,y,a],[sub(add(x,y),x,a)],eq(a,y),
  mp(eq(add(x,a),add(x,y)),use('add_left_cancel',a,y,x),
    subEq(add(x,y),x,a,witness(y,'rfl'))))

export const pick=(tag,x,y,z,ordered,h,d)=>{
  const [l,r]=tag==='min'?[x,y]:[y,x]
  return ordered?mp(le(x,y),left(imp(le(y,x),eq(z,r)),d),h):
    mp(le(y,x),right(imp(le(x,y),eq(z,l)),d),h)
}
for(const [name,graph,l,r] of [['min',minimum,x,y],['max',maximum,y,x]]){
  const cond=ex(a,graph(x,y,a))
  lemma(name+'_total',[x,y],[],cond,cases(cond,le(x,y),
    witness(l,both(intro('rfl'),intro(eqLE(l,r)))),
    witness(r,both(intro(absurd(mp(le(x,y),'hyp'))),intro('rfl')))))
  const get=(z,side)=>pick(name,x,y,z,side,side?'hyp':opposite(x,y))
  lemma(name+'_unique',[x,y,a,b],[graph(x,y,a),graph(x,y,b)],eq(a,b),
    cases(eq(a,b),le(x,y),
      via(l,get(a,true),sym(get(b,true))),via(r,get(a,false),sym(get(b,false)))))
  lemma(name+'_of_le',[x,y,a],[graph(x,y,a),le(x,y)],eq(a,l),pick(name,x,y,a,true))
  lemma(name+'_of_ge',[x,y,a],[graph(x,y,a),le(y,x)],eq(a,r),pick(name,x,y,a,false))
}
