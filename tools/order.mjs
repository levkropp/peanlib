import {vars,v,add,mul,s,eq,le,lt,neg,imp,ex,ap,mp,lemma,apply,use,via,witness,
  intro,absurd,sym,subst,gap,have,rw,cases,obtain} from './calculus.mjs'
export const refl = a => use('le_refl',a)
export const zero = a => use('zero_le',a)
export const fromEq = (a,b,d='ring') => mp(eq(a,b),use('le_of_eq',a,b),d)
export const trans = (a,b,c,d,e) => ap(use('le_trans',a,b,c),[le(a,b),d],[le(b,c),e])
export const plus = (a,b,c,d,p,q) => ap(use('add_le_add',a,b,c,d),[le(a,b),p],[le(c,d),q])
export const times = (a,b,c,d,p,q) => ap(use('mul_le_mul',a,b,c,d),[le(a,b),p],[le(c,d),q])
export const cancel = (a,b,c,p) => mp(le(add(a,c),add(b,c)),use('add_le_cancel',a,b,c),p)
export const prev = (a,d='hyp') => mp(neg(eq(a,0)),use('pred_exists',a),d)
export const succLe = (a,b,p) => mp(le(a,b),use('succ_le_succ',a,b),p)
export const opposite = (a,b,d) => mp(neg(le(a,b)),use('le_of_not_le',a,b),d)
export const conflict = (a,b,p,q) => mp(lt(a,a),use('lt_irrefl',a),trans(s(a),b,a,p,q))
export const strict = (a,b,p,q) => ap(use('lt_of_le_ne',a,b),[le(a,b),p],[neg(eq(a,b)),q])
export const ne = (a,b,d) => mp(lt(a,b),use('lt_ne',a,b),d)
export const ltLe = (a,b,c,p,q) => trans(s(a),b,c,p,q)
export const leLt = (a,b,c,p,q) => trans(s(a),s(b),c,succLe(a,b,p),q)
export const weaken = (a,b,d) => trans(a,s(a),b,use('le_succ',a),d)
export const eqLE = (a,b,p,q) => ap(use('le_antisymm',a,b),[le(a,b),p],[le(b,a),q])
export const convert = (a,b,x,y,p,l='ring',r='ring') =>
  trans(a,x,b,fromEq(a,x,l),trans(x,y,b,p,fromEq(y,b,r)))
export const change = (predicate,a,b,e,d) => {
  const t=v('replacement')
  return subst(t,predicate(t),a,b,e,d)
}
const [a,b,c,d,x,y]=vars('a b c d x y')
lemma('rp_not_le',[a,b],[neg(le(a,b))],lt(b,a),
  strict(b,a,opposite(a,b),intro(mp(le(a,b),'hyp',fromEq(a,b,sym())))))
lemma('rp_not_lt',[a,b],[neg(lt(a,b))],le(b,a),
  ['dne',intro(mp(lt(a,b),'hyp',apply('rp_not_le',[b,a])))])
export const notLe = (a,b,d) => apply('rp_not_le',[a,b],[d])
export const notLt = (a,b,d) => apply('rp_not_lt',[a,b],[d])
lemma('rp_succ_cancel',[a,b],[le(s(a),s(b))],le(a,b),
  cancel(a,b,1,convert(add(a,1),add(b,1),s(a),s(b),'hyp')))
export const unsucc = (a,b,p) => apply('rp_succ_cancel',[a,b],[p])
lemma('rp_add_lt_add',[a,b,c,d],[lt(a,b),le(c,d)],lt(add(a,c),add(b,d)),
  trans(s(add(a,c)),add(s(a),c),add(b,d),fromEq(s(add(a,c)),add(s(a),c),sym(use('succ_add',a,c))),
    plus(s(a),b,c,d)))
export const plusLt = (a,b,c,d,p,q) => apply('rp_add_lt_add',[a,b,c,d],[p,q])
lemma('rp_mul_lt_mul',[a,b,c,d],[lt(a,b),lt(0,c),le(c,d)],lt(mul(a,c),mul(b,d)),
  trans(s(mul(a,c)),mul(s(a),c),mul(b,d),
    convert(s(mul(a,c)),mul(s(a),c),add(mul(a,c),1),add(mul(a,c),c),plus(mul(a,c),mul(a,c),1,c,refl(mul(a,c)))),
    times(s(a),b,c,d)))
export const timesLt = (a,b,c,d,p,q,r) => apply('rp_mul_lt_mul',[a,b,c,d],[p,q,r])
lemma('rp_add_lt_cancel',[a,b,c],[lt(add(a,c),add(b,c))],lt(a,b),
  cancel(s(a),b,c,trans(add(s(a),c),s(add(a,c)),add(b,c),
    fromEq(add(s(a),c),s(add(a,c)),use('succ_add',a,c)),'hyp')))
export const cancelLt = (a,b,c,p) => apply('rp_add_lt_cancel',[a,b,c],[p])
lemma('rp_mul_lt_cancel',[a,b,c],[lt(mul(a,c),mul(b,c))],lt(a,b),
  notLe(b,a,intro(conflict(mul(a,c),mul(b,c),'hyp',times(b,a,c,c,'hyp',refl(c))))))
export const cancelMulLt = (a,b,c,d) => apply('rp_mul_lt_cancel',[a,b,c],[d])
lemma('rp_zero_equal',[a],[le(a,0)],eq(a,0),eqLE(a,0,'hyp',zero(a)))
lemma('rp_pos_succ',[a],[],lt(0,s(a)),succLe(0,a,zero(a)))
export const posSucc = a=>use('rp_pos_succ',a)
lemma('rp_pos_pred',[a],[lt(0,a)],ex(x,eq(a,s(x))),
  prev(a,intro(mp(eq(0,a),ne(0,a),sym()))))
export const posPred = (a,p) => apply('rp_pos_pred',[a],[p])
lemma('rp_mul_pos',[a,b],[lt(0,a),lt(0,b)],lt(0,mul(a,b)),
  trans(1,mul(1,1),mul(a,b),fromEq(1,mul(1,1),sym(use('one_mul',1))),times(1,a,1,b)))
export const posMul = (a,b,p,q) => apply('rp_mul_pos',[a,b],[p,q])
