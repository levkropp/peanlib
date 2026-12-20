import {vars,s,eq,lt,le,neg,imp,and,conj,ex,intro,mp,pack,both,left,right,unpack,obtain,
  witness,via,sym,lemma,apply,use,have,absurd,cases} from './calculus.mjs'
import {zero,succLe,conflict,strict,ne,ltLe,leLt,weaken,change,notLt,unsucc,posPred} from './order.mjs'

// Index i in a minor of a matrix whose pivot is t occupies position
// skip(t,i) in the original matrix. turn(t,_) moves the pivot to zero.
const parts=(t,i,x)=>[imp(lt(i,t),eq(x,i)),imp(le(t,i),eq(x,s(i)))]
export const skip=(t,i,x)=>and(...parts(t,i,x))
const rotation=(t,x,y)=>[imp(lt(x,t),eq(y,s(x))),imp(eq(x,t),eq(y,0)),imp(lt(t,x),eq(y,x))]
export const turn=(t,x,y)=>conj(...rotation(t,x,y))

const [t,i,j,n,x,y,w]=vars('pivot i j length position y w')
const before=(t,i,x,d,h)=>mp(lt(i,t),left(parts(t,i,x)[1],d),h)
const after=(t,i,x,d,h)=>mp(le(t,i),right(parts(t,i,x)[0],d),h)
const impossible=(i,t)=>intro(absurd(conflict(i,t)))
const low=(t,i)=>both(intro('rfl'),impossible(i,t))
const high=(t,i)=>both(impossible(i,t),intro('rfl'))
lemma('minor_index_total',[t,i],[],ex(x,skip(t,i,x)),
  cases(ex(x,skip(t,i,x)),lt(i,t),witness(i,low(t,i)),
    have(le(t,i),notLt(i,t),witness(s(i),high(t,i)))))
lemma('minor_index_unique',[t,i,x,y],[skip(t,i,x),skip(t,i,y)],eq(x,y),
  cases(eq(x,y),lt(i,t),via(i,before(t,i,x),sym(before(t,i,y))),
    have(le(t,i),notLt(i,t),via(s(i),after(t,i,x),sym(after(t,i,y))))))

lemma('minor_index_avoid',[t,i,x],[skip(t,i,x)],neg(eq(x,t)),
  cases(neg(eq(x,t)),lt(i,t),change(h=>neg(eq(h,t)),i,x,sym(before(t,i,x)),ne(i,t)),
    have(le(t,i),notLt(i,t),intro(mp(eq(t,s(i)),ne(t,s(i),succLe(t,i)),
      via(x,sym(),after(t,i,x)))))))
const turnLow=pack(intro('rfl'),intro(absurd(mp(eq(i,t),ne(i,t)))),
  intro(absurd(conflict(i,t,'hyp',weaken(t,i)))))
const turnHigh=pack(intro(absurd(conflict(t,s(i),'hyp',weaken(s(i),t)))),intro(absurd(mp(eq(t,s(i)),ne(t,s(i)),sym()))),intro('rfl'))
lemma('minor_index_turn',[t,i,x],[skip(t,i,x)],turn(t,x,s(i)),
  cases(turn(t,x,s(i)),lt(i,t),change(h=>turn(t,h,s(i)),i,x,sym(before(t,i,x)),turnLow),
    have(le(t,i),notLt(i,t),have(lt(t,s(i)),succLe(t,i),
      change(h=>turn(t,h,s(i)),s(i),x,sym(after(t,i,x)),turnHigh)))))
const eqTurn=(p,h)=>via(h,mp(p,'hyp'),sym(mp(p,'hyp')))
const tu=cases(eq(y,w),lt(x,t),eqTurn(lt(x,t),s(x)),
  cases(eq(y,w),eq(x,t),eqTurn(eq(x,t),0),
    have(lt(t,x),strict(t,x,notLt(x,t),intro(mp(eq(x,t),'hyp',sym()))),
      eqTurn(lt(t,x),x))))
lemma('minor_turn_unique',[t,x,y,w],[turn(t,x,y),turn(t,x,w)],eq(y,w),
  unpack(rotation(t,x,y),'hyp',unpack(rotation(t,x,w),'hyp',tu)))
lemma('minor_index_injective',[t,i,j,x],[skip(t,i,x),skip(t,j,x)],eq(i,j),
  mp(eq(s(i),s(j)),['inj',i,j],apply('minor_turn_unique',[t,x,s(i),s(j)],
    [apply('minor_index_turn',[t,i,x]),apply('minor_index_turn',[t,j,x])])))

// The range omits exactly one position, including the boundary pivots.
const prevSlot=obtain(i,eq(x,s(i)),posPred(x,leLt(0,t,x,zero(t))),
  have(le(t,i),unsucc(t,i,change(h=>lt(t,h),x,s(i),'hyp','hyp')),
    witness(i,change(h=>skip(t,i,h),s(i),x,sym(),high(t,i)))))
lemma('minor_index_inverse',[t,x],[neg(eq(x,t))],ex(i,skip(t,i,x)),
  cases(ex(i,skip(t,i,x)),lt(x,t),witness(x,low(t,x)),
    have(lt(t,x),strict(t,x,notLt(x,t),intro(mp(eq(x,t),'hyp',sym()))),prevSlot)))
const lowRange=both(intro(change(h=>lt(h,s(n)),i,x,sym(before(t,i,x)),
  ltLe(i,n,s(n),'hyp',use('le_succ',n)))),intro(ltLe(i,t,n)))
const highRange=both(intro(change(h=>lt(h,s(n)),s(i),x,sym(after(t,i,x)),succLe(s(i),n))),
  intro(unsucc(s(i),n,change(h=>lt(h,s(n)),x,s(i),after(t,i,x),'hyp'))))
const fit=(i,x,n)=>and(imp(lt(i,n),lt(x,s(n))),imp(lt(x,s(n)),lt(i,n)))
lemma('minor_index_bounds',[t,i,x,n],[le(t,n),skip(t,i,x)],fit(i,x,n),
  cases(fit(i,x,n),lt(i,t),lowRange,have(le(t,i),notLt(i,t),highRange)))
export const widenSlot=(t,i,x,n,p,q,r)=>mp(lt(i,n),left(imp(lt(x,s(n)),lt(i,n)),
  apply('minor_index_bounds',[t,i,x,n],[p,q])),r)
export const narrowSlot=(t,i,x,n,p,q,r)=>mp(lt(x,s(n)),right(imp(lt(i,n),lt(x,s(n))),
  apply('minor_index_bounds',[t,i,x,n],[p,q])),r)
