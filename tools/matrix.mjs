// A matrix entry with two arbitrary values. Both are codes, so neither
// this definition nor its block law needs an ordered scalar type.
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,
  intro,intros,mp,ap,pack,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,
  via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr} from './calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,prev,succLe,opposite,conflict,strict,ne,
  ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelLt,cancelMulLt,
  posSucc,posPred,posMul} from './order.mjs'

export const pair=(a,b)=>['pair',a,b]
export const choices=(i,j,d,z,x)=>[imp(eq(i,j),eq(x,d)),imp(neg(eq(i,j)),eq(x,z))]
export const select=(i,j,d,z,x)=>and(...choices(i,j,d,z,x))
const [i,j,t,u,d,z,x,y,h,w,r]=vars('row column rowTag columnTag diagonal other local out value previous code')
const yes=(i,j,d,z,x,proof,e)=>mp(eq(i,j),left(choices(i,j,d,z,x)[1],proof),e)
const no=(i,j,d,z,x,proof,e)=>mp(neg(eq(i,j)),right(choices(i,j,d,z,x)[0],proof),e)
const miss=intro(absurd(mp(eq(i,j),'hyp')))
lemma('matrix_selector_total',[i,j,d,z],[],ex(x,select(i,j,d,z,x)),
  cases(ex(x,select(i,j,d,z,x)),eq(i,j),
    witness(d,both(intro('rfl'),miss)),witness(z,both(miss,intro('rfl')))))
lemma('matrix_selector',[i,j,d,z,x,y],[select(i,j,d,z,x),select(i,j,d,z,y)],eq(x,y),
  cases(eq(x,y),eq(i,j),
    via(d,yes(i,j,d,z,x),sym(yes(i,j,d,z,y))),
    via(z,no(i,j,d,z,x),sym(no(i,j,d,z,y)))))
const a=pair(t,i),b=pair(u,j)
const local=select(i,j,d,z,x),outer=y=>select(t,u,x,z,y),whole=y=>select(a,b,d,z,y)
const inj=mp(eq(a,b),use('pair_inj',t,i,u,j))
const match=intro(via(x,yes(t,u,x,z,y,'hyp',left(eq(i,j),inj)),
  yes(i,j,d,z,x,'hyp',right(eq(t,u),inj))))
const distinct=intro(cases(eq(y,z),eq(t,u),via(x,yes(t,u,x,z,y),
  no(i,j,d,z,x,'hyp',intro(mp(eq(a,b),'hyp',rw(i,j,'hyp',rw(t,u,'hyp','rfl')))))),
  no(t,u,x,z,y)))
lemma('matrix_join',[t,u,i,j,d,z,x,y],[local,outer(y)],whole(y),both(match,distinct))
const converse=obtain(h,outer(h),use('matrix_selector_total',t,u,x,z),rw(y,h,
  apply('matrix_selector',[a,b,d,z,y,h],['hyp',apply('matrix_join',[t,u,i,j,d,z,x,h])]),'hyp'))
lemma('matrix_blocks',[t,u,i,j,d,z,x,y],[local],and(imp(outer(y),whole(y)),imp(whole(y),outer(y))),
  both(intro(apply('matrix_join',[t,u,i,j,d,z,x,y])),intro(converse)))
// The characteristic property of the address code, useful independently
// of the chosen scalar values or matrix dimensions.
lemma('matrix_address',[t,u,i,j],[],and(imp(eq(a,b),and(eq(t,u),eq(i,j))),
  imp(and(eq(t,u),eq(i,j)),eq(a,b))),both(use('pair_inj',t,i,u,j),
  intro(rw(t,u,left(eq(i,j)),rw(i,j,right(eq(t,u)),'rfl')))))
