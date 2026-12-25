import {vars,s,add,mul,eq,lt,le,impl,all,every,gen,gens,intro,intros,obtain,witness,via,sym,
  rw,lemma,apply,have,invoke,induct,cases,congr} from './calculus.mjs'
import {refl,fromEq,trans,plus,prev,leLt,convert,change,notLe,notLt,cancelLt} from './order.mjs'
import {coprime as C,sub,factorial as F,ascFactorial as A,descFactorial as Dn} from './graphs.mjs'
import {prime as Pr} from './sequence.mjs'
import {addCan} from './divisibility.mjs'
import {readFact} from './recursion.mjs'
import {subEq} from './truncated.mjs'
import {readSub} from './log-division.mjs'
import {flipC} from './coprime.mjs'
import {mulCancel} from './mod-cancel.mjs'
import {factNz} from './fact.mjs'
import {atChoose} from './choose.mjs'
import {readChoose} from './pascal.mjs'
import {exactSub} from './multichoose.mjs'
import {readAsc,sameAsc,descValue} from './ordered-selections.mjs'
import {descAt,emptyD,finishD} from './descending.mjs'
import {atA,ascAt,ascApply,fromA,stepA} from './ascending.mjs'
import {cProduct} from './totient-period.mjs'

const [n,k,x,j,y,z,r,f,g,w,t,q,a,b,p,u,i,v1,v2]=vars(
  'number length first extra second result residual small large final next difference left right prime quotient position v1 v2')
const sum=add(n,k),end=add(k,j)

// Concatenate adjacent ascending intervals by induction on the length
// of the second one. Empty intervals have product one.
const along=j=>every([y,z],impl(A(sum,j,y),A(n,add(k,j),z),eq(mul(x,y),z)))
const first=gens([y,z],intros(2,via(x,rw(y,1,apply('nat_asc_factorial_zero',[sum,y])),
  sameAsc(n,k,x,z,'hyp',atA(n,add(k,0),k,z,'ring')))))
const ih=invoke([v1,v2],[A(sum,j,v1),A(n,end,v2)],eq(mul(x,v1),v2),[u,w])
const done=stepA(n,end,z,w,atA(n,add(k,s(j)),s(end),z,'ring'))
const extend=via(mul(add(n,end),mul(x,u)),rw(y,mul(add(sum,j),u),stepA(sum,j,y,u)),
  mul(add(n,end),w),rw(mul(x,u),w,ih),sym(done))
const next=gens([y,z],intros(2,readAsc(sum,j,u,readAsc(n,end,w,extend))))
lemma('asc_factorial_join',[n,k,x],[A(n,k,x)],all(j,along(j)),induct(j,first,next))
export const joinA=(n,k,j,x,y,z,h,p,e)=>invoke([i,v1,v2],
  [A(add(n,k),i,v1),A(n,add(k,i),v2)],eq(mul(x,v1),v2),[j,y,z],[p,e],
  apply('asc_factorial_join',[n,k,x],[h]))
lemma('nat_asc_factorial_mul_asc_factorial',[n,k,j,x,y,z],
  [A(n,k,x),A(sum,j,y),A(n,end,z)],eq(mul(x,y),z),joinA(n,k,j,x,y,z))
const gives=(n,k,x)=>ascAt(n,k,t=>eq(t,x))
const fromValue=(n,k,x,z)=>ascApply(n,k,t=>eq(t,x),z)
const combine=readAsc(n,k,u,readAsc(sum,j,w,via(mul(u,w),sym(joinA(n,k,j,u,w,z)),
  rw(u,x,fromValue(n,k,x,u),rw(w,y,fromValue(sum,j,y,w))))))
lemma('mathlib_meta_norm_num_asc_factorial_aux',[n,k,j,x,y],[gives(n,k,x),gives(sum,j,y)],
  gives(n,end,mul(x,y)),gen(z,intro(combine)))

// Both order statements compare two descending factorials in the
// same column. A length of zero needs a separate empty product.
const equal=via(1,apply('nat_asc_factorial_zero',[a,x],[atA(a,k,0,x,'hyp')]),
  sym(apply('nat_asc_factorial_zero',[b,y],[atA(b,k,0,y,'hyp')])))
export const monoD=(a,b,k,x,y,h,d,e)=>invoke([v1,v2],[Dn(a,k,v1),Dn(b,k,v2)],le(v1,v2),
  [x,y],[d,e],apply('nat_desc_factorial_le',[k,a,b],[h]))
const reduce=(m,x)=>fromA(m,k,x,add(m,j),'hyp',sym(rw(k,s(j),'hyp')))
const compare=obtain(j,eq(k,s(j)),prev(k),monoD(add(a,j),add(b,j),k,x,y,plus(a,b,j,j,'hyp',refl(j)),
  reduce(a,x),reduce(b,y)))
lemma('nat_asc_factorial_le',[k,a,b],[le(a,b)],every([x,y],impl(A(a,k,x),A(b,k,y),le(x,y))),
  gens([x,y],intros(2,cases(le(x,y),eq(k,0),fromEq(x,y,equal),compare))))

// For descending intervals, split at a ≤ b. Outside the triangle
// at least one interval vanishes. Inside, clear the common nonzero
// factorial of the remaining tail.
const zeroCase=cases(eq(mul(y,x),0),lt(n,a),rw(x,0,emptyD(n,a,x)),
  rw(y,0,emptyD(r,k,y,cancelLt(r,k,a,convert(s(add(r,a)),add(k,a),s(n),b,'hyp',
    ['congrS',via(add(a,r),'ring',subEq(n,a,r,notLt(n,a)))],via(add(a,k),sym(subEq(b,a,k)),'ring'))))))
const outsideCase=via(0,zeroCase,sym(emptyD(n,b,z)))
const before=trans(a,b,n)
const leftSum=subEq(n,a,r,before)
const rightSum=subEq(n,b,t)
const take=subEq(b,a,k)
const tail=addCan(add(k,t),r,a,via(add(add(a,k),t),'ring',add(b,t),
  congr(i,add(i,t),add(a,k),b,take),n,rightSum,sym(leftSum)))
const smaller=finishD(r,k,t,f,y,g,witness(t,tail),exactSub(r,k,t,tail))
const earlier=finishD(n,a,r,g,x,w,before)
const last=finishD(n,b,t,f,z,w)
const cleared=via(mul(mul(f,y),x),'ring',mul(g,x),rw(mul(f,y),g,smaller),w,earlier,mul(f,z),sym(last),'ring')
const inside=readSub(n,b,t,readFact(t,f,readFact(r,g,readFact(n,w,
  mulCancel(mul(y,x),z,f,cleared,factNz(t,f))))))
const split=[sub(n,a,r),sub(b,a,k),Dn(r,k,y),Dn(n,a,x),Dn(n,b,z)]
const result=eq(mul(y,x),z)
lemma('nat_desc_factorial_mul_desc_factorial',[a,b,n],[le(a,b)],every([r,k,y,x,z],impl(...split,result)),
  gens([r,k,y,x,z],intros(5,cases(result,le(b,n),inside,have(lt(n,b),notLe(b,n),outsideCase)))))

// No prime above the row divides a positive entry or its ordering count.
const cof=invoke([v1],[F(k,v1)],C(p,v1),[f],[],
  apply('nat_prime_coprime_factorial_of_lt',[p,k],['hyp',leLt(k,n,p)]))
const cob=atChoose(n,k,t=>C(p,t),y,'hyp',apply('nat_prime_coprime_choose_of_lt',[p,k,n]))
const bothClean=flipC(mul(f,y),p,cProduct(f,y,p,flipC(p,f,cof),flipC(p,y,cob)))
lemma('nat_prime_coprime_desc_factorial_of_lt_of_le',[p,n,k],[Pr(p),lt(n,p),le(k,n)],
  descAt(n,k,t=>C(p,t)),gen(z,intro(readFact(k,f,readChoose(n,k,y,
    change(t=>C(p,t),mul(f,y),z,sym(descValue(n,k,z,f,y)),bothClean))))))
