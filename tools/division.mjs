import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,
  intro,intros,mp,ap,pack,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,
  via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr} from './calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,prev,succLe,opposite,conflict,strict,ne,
  ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelLt,cancelMulLt,
  posSucc,posPred,posMul} from './order.mjs'
import {division as D,remainder as R,quotient as Q} from './graphs.mjs'
import {rem} from './beta.mjs'
import {pos,contradict,iff,forward,reverse,addCan} from './divisibility.mjs'

const [n,m,a,b,q,r,p,z,j,k,x,y,u,w,t]=vars('number divisor a b quotient remainder second other j k x y u w temporary')
const F=(n,m,q,r)=>eq(add(mul(m,q),r),n)
const mult=(n,m,r)=>{const h=v('factor');return ex(h,F(n,m,h,r))}
const existsD=(n,m)=>{const [q,r]=vars('q r');return exists([q,r],D(n,m,q,r))}
const qa=(n,m,q)=>{const r=v('rest');return ex(r,D(n,m,q,r))}
const ra=(n,m,r)=>and(lt(r,m),mult(n,m,r))
export const qzero=(n,m,q,h,d)=>mp(eq(m,0),left(imp(lt(0,m),qa(n,m,q)),d),h)
export const rzero=(n,m,r,h,d)=>mp(eq(m,0),left(imp(lt(0,m),ra(n,m,r)),d),h)
export const quotWitness=(n,m,q,h,d)=>mp(lt(0,m),right(imp(eq(m,0),eq(q,0)),d),h)
export const remWitness=(n,m,r,h,d)=>mp(lt(0,m),right(imp(eq(m,0),eq(r,n)),d),h)
export const readDiv=(n,m,q,r,body,d='hyp')=>unpack([lt(r,m),F(n,m,q,r)],d,body)
export const openQ=(n,m,q,r,body,h,d)=>obtain(r,D(n,m,q,r),quotWitness(n,m,q,h,d),readDiv(n,m,q,r,body))
export const openR=(n,m,r,q,body,h,d)=>unpack([lt(r,m),mult(n,m,r)],remWitness(n,m,r,h,d),
  obtain(q,F(n,m,q,r),'hyp',have(D(n,m,q,r),both('hyp','hyp'),body)))
const NZ=(m,d)=>intro(absurd(mp(eq(0,m),ne(0,m,d),sym())))
const zeroImpossible=m=>intro(contradict(eq(0,m),ne(0,m),sym()))

lemma('division_total',[n,m],[lt(0,m)],existsD(n,m),
  obtain(k,eq(m,s(k)),posPred(m),
    change(t=>existsD(n,t),s(k),m,sym(),
      obtain(r,rem(n,k,r),use('rp_rem_total',k,n),
        unpack([lt(r,s(k)),mult(n,s(k),r)],'hyp',
          obtain(q,F(n,s(k),q,r),'hyp',witnesses([q,r],both('hyp','hyp'))))))))
const agree=(q,r,p,z)=>apply('rp_quot_le',[n,k,z,r,p,q])
const agreeQuot=eqLE(q,p,agree(q,r,p,z),agree(p,z,q,r))
const equalRest=addCan(r,z,mul(s(k),q),via(n,'hyp',add(mul(s(k),p),z),sym(),
  congr(t,add(mul(s(k),t),z),p,q,sym(agreeQuot))))
const switchM=(q,r)=>change(t=>D(n,t,q,r),m,s(k),'hyp','hyp')
lemma('division_unique',[n,m,q,r,p,z],[D(n,m,q,r),D(n,m,p,z)],and(eq(q,p),eq(r,z)),
  obtain(k,eq(m,s(k)),posPred(m,leLt(0,r,m,zero(r),left(F(n,m,q,r)))),
    readDiv(n,s(k),q,r,readDiv(n,s(k),p,z,both(agreeQuot,equalRest),switchM(p,z)),switchM(q,r))))
export const sameQ=(n,m,q,r,p,z,d,e)=>left(eq(r,z),apply('division_unique',[n,m,q,r,p,z],[d,e]))
export const sameR=(n,m,q,r,p,z,d,e)=>right(eq(q,p),apply('division_unique',[n,m,q,r,p,z],[d,e]))

lemma('division_quotient',[n,m,q,r],[D(n,m,q,r)],Q(n,m,q),
  both(NZ(m,leLt(0,r,m,zero(r),left(F(n,m,q,r)))),intro(witness(r,'hyp'))))
lemma('division_remainder',[n,m,q,r],[D(n,m,q,r)],R(n,m,r),
  both(NZ(m,leLt(0,r,m,zero(r),left(F(n,m,q,r)))),
    intro(both(left(F(n,m,q,r)),witness(q,right(lt(r,m)))))))
const division=(q,r,body)=>obtainAll([q,r],D(n,m,q,r),apply('division_total',[n,m],[pos(m)]),body)
lemma('quotient_total',[n,m],[],ex(q,Q(n,m,q)),
  cases(ex(q,Q(n,m,q)),eq(m,0),witness(0,both(intro('rfl'),zeroImpossible(m))),
    division(q,r,witness(q,apply('division_quotient',[n,m,q,r])))))
lemma('remainder_total',[n,m],[],ex(r,R(n,m,r)),
  cases(ex(r,R(n,m,r)),eq(m,0),witness(n,both(intro('rfl'),zeroImpossible(m))),
    division(q,r,witness(r,apply('division_remainder',[n,m,q,r])))))
lemma('quotient_unique',[n,m,q,p],[Q(n,m,q),Q(n,m,p)],eq(q,p),
  cases(eq(q,p),eq(m,0),via(0,qzero(n,m,q),sym(qzero(n,m,p))),
    openQ(n,m,q,r,openQ(n,m,p,z,sameQ(n,m,q,r,p,z),pos(m)),pos(m))))
lemma('remainder_unique',[n,m,r,z],[R(n,m,r),R(n,m,z)],eq(r,z),
  cases(eq(r,z),eq(m,0),via(n,rzero(n,m,r),sym(rzero(n,m,z))),
    openR(n,m,r,q,openR(n,m,z,p,sameR(n,m,q,r,p,z),pos(m)),pos(m))))
lemma('quot_rem',[n,m,q,r],[lt(0,m),Q(n,m,q),R(n,m,r)],D(n,m,q,r),
  openQ(n,m,q,z,openR(n,m,r,p,change(t=>D(n,m,q,t),z,r,sameR(n,m,q,z,p,r),'hyp'))))
lemma('quot_rem_identity',[n,m,q,r],[Q(n,m,q),R(n,m,r)],F(n,m,q,r),
  cases(F(n,m,q,r),eq(m,0),
    via(r,via(add(0,r),congr(t,add(t,r),mul(m,q),0,
      via(mul(0,q),congr(t,mul(t,q),m,0),use('zero_mul',q))),use('zero_add',r)),rzero(n,m,r)),
    right(lt(r,m),apply('quot_rem',[n,m,q,r],[pos(m)]))))

lemma('quotient_zero_divisor',[n,q],[Q(n,0,q)],eq(q,0),qzero(n,0,q,'rfl'))
lemma('remainder_zero_divisor',[n,r],[R(n,0,r)],eq(r,n),rzero(n,0,r,'rfl'))
lemma('quotient_zero',[m,q],[Q(0,m,q)],eq(q,0),
  apply('quotient_unique',[0,m,q,0],['hyp',both(intro('rfl'),intro(witness(0,both('hyp','ring'))))]))
lemma('remainder_zero',[m,r],[R(0,m,r)],eq(r,0),
  apply('remainder_unique',[0,m,r,0],['hyp',both(intro('rfl'),intro(both('hyp',witness(0))))]))

lemma('quotient_lower',[n,m,q],[Q(n,m,q)],le(mul(m,q),n),
  obtain(r,R(n,m,r),use('remainder_total',n,m),witness(r,apply('quot_rem_identity',[n,m,q,r]))))
lemma('quotient_upper',[n,m,q],[lt(0,m),Q(n,m,q)],lt(n,mul(m,s(q))),
  openQ(n,m,q,r,convert(s(n),mul(m,s(q)),s(add(r,mul(m,q))),add(m,mul(m,q)),
    plusLt(r,m,mul(m,q),mul(m,q),'hyp',refl(mul(m,q))),
    ['congrS',via(add(mul(m,q),r),sym(),'ring')])))
export const lowerQ=(n,m,q,d)=>apply('quotient_lower',[n,m,q],[d])
export const upperQ=(n,m,q,h,d)=>apply('quotient_upper',[n,m,q],[h,d])
lemma('le_quotient_iff',[n,m,q,k],[lt(0,m),Q(n,m,q)],iff(le(k,q),le(mul(m,k),n)),
  both(intro(trans(mul(m,k),mul(m,q),n,times(m,m,k,q,refl(m)),lowerQ(n,m,q))),
    intro(['dne',intro(conflict(n,mul(m,k),
      ltLe(n,mul(m,s(q)),mul(m,k),upperQ(n,m,q),times(m,m,s(q),k,refl(m),notLe(k,q)))))])))
export const toMul=(n,m,q,k,d,h,p)=>forward(le(k,q),le(mul(m,k),n),apply('le_quotient_iff',[n,m,q,k],[h,p]),d)
export const toQuot=(n,m,q,k,d,h,p)=>reverse(le(k,q),le(mul(m,k),n),apply('le_quotient_iff',[n,m,q,k],[h,p]),d)

const A=add(a,1),B=add(b,2)
const big=convert(s(A),mul(B,A),s(mul(1,A)),mul(B,A),
  timesLt(1,B,A,A,witness(b),witness(a),refl(A)))
lemma('nat_div_lt_self_prime',[a,b,q],[Q(A,B,q)],lt(q,A),
  notLe(A,q,intro(conflict(A,mul(B,A),big,toMul(A,B,q,A,'hyp',witness(s(b)))))))
const order=(a,b,x,y,z,w)=>toQuot(z,a,w,y,
  toQuot(n,b,z,mul(a,y),convert(mul(b,mul(a,y)),n,mul(a,mul(b,y)),n,
    toMul(n,a,x,mul(b,y),lowerQ(x,b,y),pos(a))),pos(b)),pos(a))
const commutative=eqLE(y,w,order(a,b,x,y,z,w),order(b,a,z,w,x,y))
const zeroFirst=(a,b,x,y,w)=>via(0,apply('quotient_zero',[b,y],[
  change(t=>Q(t,b,y),x,0,qzero(n,a,x),'hyp')]),sym(qzero(z,a,w)))
lemma('nat_div_right_comm',[n,a,b,x,y,z,w],[Q(n,a,x),Q(x,b,y),Q(n,b,z),Q(z,a,w)],eq(y,w),
  cases(eq(y,w),eq(a,0),zeroFirst(a,b,x,y,w),cases(eq(y,w),eq(b,0),
    sym(via(0,apply('quotient_zero',[a,w],[change(t=>Q(t,a,w),z,0,qzero(n,b,z),'hyp')]),
      sym(qzero(x,b,y)))),commutative)))
