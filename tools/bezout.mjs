import {vars,s,add,mul,eq,lt,le,impl,all,every,exists,ex,gens,intros,obtain,obtainAll,
  witness,witnesses,via,sym,rw,lemma,apply,use,invoke,induct,cases,congr} from './calculus.mjs'
import {refl,ltLe,change,unsucc,posPred} from './order.mjs'
import {gcd as G,modEq as M} from './graphs.mjs'
import {pos} from './divisibility.mjs'
import {readR,sameRemainder,identity} from './mod-order.mjs'
import {sameG,flipG,gTransfer} from './euclid.mjs'
import {msym} from './modular.mjs'
import {openR} from './division.mjs'

const [a,b,g,n,q,r,x,y,u,w,i,j,k,t]=vars(
  'a b gcd bound quotient remainder x y u w first second common predecessor')
const form=(a,b,x,y)=>add(mul(a,x),mul(b,y))
const identityFor=(a,b,g,x,y,u,w)=>eq(form(a,b,x,y),add(form(a,b,u,w),g))
const coefficients=(a,b,g)=>exists([x,y,u,w],identityFor(a,b,g,x,y,u,w))
const bounded=n=>every([a,b,g],impl(le(a,n),G(a,b,g),coefficients(a,b,g)))

// Lift a signed identity r*x + a*y = r*u + a*w + g through b = a*q + r.
// Two natural coefficients on each side replace subtraction in the language.
const plusQ=(y,z)=>add(y,mul(q,z))
const lift=identityFor(a,b,g,plusQ(y,u),x,plusQ(w,x),u)
const common=mul(mul(a,q),add(x,u))
const z=form(r,a,x,y),v2=add(form(r,a,u,w),g)
lemma('bezout_remainder_step',[a,b,g,q,r,x,y,u,w],
  [eq(add(mul(a,q),r),b),identityFor(r,a,g,x,y,u,w)],lift,
  rw(b,add(mul(a,q),r),sym(),via(add(z,common),'ring',add(v2,common),congr(t,add(t,common),z,v2),'ring')))

const edge=p=>witnesses([0,1,0,0],
  rw(g,b,sameG(a,b,g,b,'hyp',change(h=>G(h,b,b),0,a,sym(p),use('gcd_zero_left',b)))))
const small=unsucc(r,n,ltLe(r,a,s(n)))
const stepG=gTransfer(a,b,r,g,msym(a,r,b,sameRemainder(b,a,r)),flipG(a,b,g))
const descent=invoke([i,j,k],[le(i,n),G(i,j,k)],coefficients(i,j,k),[r,a,g],[small,stepG])
const descend=readR(b,a,r,openR(b,a,r,q,
  obtainAll([x,y,u,w],identityFor(r,a,g,x,y,u,w),descent,
    witnesses([plusQ(y,u),x,plusQ(w,x),u],apply('bezout_remainder_step',[a,b,g,q,r,x,y,u,w]))),pos(a)))
const unfold=p=>gens([a,b,g],intros(2,p))
lemma('bezout_bounded',[],[],all(n,bounded(n)),induct(n,unfold(edge(apply('rp_zero_equal',[a]))),
  unfold(cases(coefficients(a,b,g),eq(a,0),edge('hyp'),descend))))
lemma('bezout',[a,b,g],[G(a,b,g)],coefficients(a,b,g),
  invoke([n,i,j,k],[le(i,n),G(i,j,k)],coefficients(i,j,k),[a,a,b,g],[refl(a)],use('bezout_bounded')))

// Turn a possibly negative first coefficient x − u into the natural
// x + (b−1)*u without changing its class modulo positive b.
const adjusted=add(x,mul(t,u))
const carry=mul(mul(a,t),u)
const src=form(a,b,x,y),dst=add(form(a,b,u,w),g)
const balance=via(add(src,carry),'ring',add(dst,carry),congr(i,add(i,carry),src,dst),
  rw(b,s(t),'hyp'))
lemma('bezout_mod',[a,b,g],[G(a,b,g),lt(0,b)],ex(i,M(b,mul(a,i),g)),
  obtainAll([x,y,u,w],identityFor(a,b,g,x,y,u,w),apply('bezout',[a,b,g]),
    obtain(t,eq(b,s(t)),posPred(b),witness(adjusted,witnesses([y,add(mul(a,u),w)],balance)))))
