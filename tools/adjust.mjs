// Arithmetic for the β extension lemma. For each new index i construct
// a step that vanishes at all prior moduli and has remainder one at i.
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,
  intro,intros,mp,ap,pack,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,
  via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr} from './calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,prev,succLe,opposite,conflict,strict,ne,
  ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelLt,cancelMulLt,
  posSucc,posPred,posMul} from './order.mjs'
import {divides,modulus} from './sequence.mjs'

export function covers(c,n){
  const r=v('difference')
  return all(r,impl(lt(0,r),le(r,n),divides(r,c)))
}
export const suitable=(c,n)=>and(lt(0,c),covers(c,n))
export const jump=(m,w)=>s(mul(m,w))
export function correction(c,i,w,k){
  const j=v('earlier')
  return all(j,imp(lt(j,k),divides(modulus(c,j),jump(modulus(c,i),w))))
}
const [a,b,c,d,e,r,k,n,i,j,h,t,u,w,B]=vars('a b scale d e difference k length index prior h t u w bound')

lemma('rp_dvd_mul',[a,b,c],[divides(a,b)],divides(a,mul(b,c)),
  obtain(d,eq(mul(a,d),b),'hyp',witness(mul(d,c),
    via(mul(mul(a,d),c),sym(use('mul_assoc',a,d,c)),congr(h,mul(h,c),mul(a,d),b)))))
export const dvdMul=(a,b,c,p)=>apply('rp_dvd_mul',[a,b,c],[p])
lemma('rp_le_mul_pos',[a,b],[lt(0,b)],le(a,mul(a,b)),
  trans(a,mul(a,1),mul(a,b),fromEq(a,mul(a,1),sym(use('mul_one',a))),times(a,a,1,b,refl(a))))
export const leMul=(a,b,p)=>apply('rp_le_mul_pos',[a,b],[p])

const scaleParts=(B,n,c)=>[lt(0,c),covers(c,n),le(B,c)]
const newScale=mul(c,s(n))
const scaleStep=gen(r,intros(2,cases(divides(r,newScale),eq(r,s(n)),
  witness(c,rw(r,s(n),'hyp',use('mul_comm',s(n),c))),
  dvdMul(r,c,s(n),invoke([d],[lt(0,d),le(d,n)],divides(d,c),[r],
    ['hyp',unsucc(r,n,strict(r,s(n)))])))))
lemma('rp_scale',[B],[],all(n,ex(c,conj(...scaleParts(B,n,c)))),
  induct(n,witness(s(B),pack(posSucc(B),gen(r,intros(2,absurd(conflict(0,r)))),use('le_succ',B))),
    obtain(c,conj(...scaleParts(B,n,c)),'hyp',unpack(scaleParts(B,n,c),'hyp',
      witness(newScale,pack(posMul(c,s(n),'hyp',posSucc(n)),scaleStep,
        trans(B,c,newScale,'hyp',leMul(c,s(n),posSucc(n)))))))))

// (t+1) · (t·(t-1)+1) = t³+1 with t positive.
const cube=t=>mul(t,mul(t,t))
lemma('rp_cube',[t],[lt(0,t)],ex(u,eq(mul(s(t),u),s(cube(t)))),
  obtain(k,eq(t,s(k)),posPred(t),witness(s(mul(t,k)),rw(t,s(k),'hyp'))))
const start=mul(s(j),c),m=s(start),M=modulus(c,i)
const gapValue=s(k)
const adjust=mul(mul(s(j),e),mul(s(j),start))
const gapEq=eq(add(s(j),k),i)
const gapLe=trans(gapValue,i,n,witness(j,via(add(s(j),k),'ring','hyp')))
// Write c = r·e with r = i-j. For w = ((j+1)e)((j+1)t) one has
// rcw = t³. This is the correction that changes a multiple of m into
// a number congruent to one modulo M.
const delta=mul(gapValue,c)
// Keep polynomial normalization on small generic terms. Expanding w or
// substituting r·e into t before normalizing would duplicate large products.
lemma('rp_mul_exchange',[a,b,c,d],[],eq(mul(mul(a,b),mul(c,d)),mul(mul(a,c),mul(b,d))),
  via(mul(a,mul(b,mul(c,d))),use('mul_assoc',a,b,mul(c,d)),
    mul(a,mul(c,mul(b,d))),congr(h,mul(a,h),mul(b,mul(c,d)),mul(c,mul(b,d)),'ring'),
    sym(use('mul_assoc',a,c,mul(b,d)))))
const V=mul(s(j),e),J=mul(s(j),start)
const rV=via(mul(s(j),mul(gapValue,e)),'ring',congr(h,mul(s(j),h),mul(gapValue,e),c))
const cJ=via(mul(mul(c,s(j)),start),sym(use('mul_assoc',c,s(j),start)),
  congr(h,mul(h,start),mul(c,s(j)),start,use('mul_comm',c,s(j))))
const align=via(mul(mul(gapValue,V),mul(c,J)),use('rp_mul_exchange',gapValue,c,V,J),
  rw(mul(gapValue,V),start,rV,rw(mul(c,J),mul(start,start),cJ,'rfl')))
const diff=via(s(mul(add(s(j),gapValue),c)),
  congr(h,s(mul(h,c)),s(i),add(s(j),gapValue),
    via(s(add(s(j),k)),['congrS',sym()],sym(['addS',s(j),k]))),
  s(add(start,delta)),['congrS',use('add_mul',s(j),gapValue,c)],sym(use('succ_add',start,delta)))
const joinedTerm=via(s(add(mul(m,adjust),mul(delta,adjust))),['addS',mul(m,adjust),mul(delta,adjust)],
  ['congrS',sym(use('add_mul',m,delta,adjust))])
const pairEnd=witnesses([add(adjust,u),adjust],
  via(add(mul(m,adjust),mul(m,u)),use('mul_add',m,adjust,u),
    add(mul(m,adjust),s(cube(start))),congr(h,add(mul(m,adjust),h),mul(m,u),s(cube(start))),
    add(mul(m,adjust),s(mul(delta,adjust))),
      congr(h,add(mul(m,adjust),s(h)),cube(start),mul(delta,adjust),sym(align)),
    jump(add(m,delta),adjust),joinedTerm,congr(h,jump(h,adjust),add(m,delta),M,sym(diff))))
const obtainScale=invoke([d],[lt(0,d),le(d,n)],divides(d,c),[gapValue],[posSucc(k),gapLe])
lemma('rp_adjust_pair',[c,n,i,j],[lt(0,c),covers(c,n),le(i,n),lt(j,i)],
  exists([u,w],eq(mul(m,u),jump(M,w))),
  gap(k,s(j),i,obtain(e,eq(mul(gapValue,e),c),obtainScale,
    obtain(u,eq(mul(m,u),s(cube(start))),apply('rp_cube',[start],[posMul(s(j),c,posSucc(j))]),pairEnd))))
const T=jump(M,w),Q=jump(M,b),mk=modulus(c,k),mj=modulus(c,j)
const joined=add(mul(w,Q),b)
lemma('rp_join_jump',[a,w,b],[],eq(jump(a,add(mul(w,jump(a,b)),b)),mul(jump(a,w),jump(a,b))),'ring')
const atK=rw(mul(T,Q),mul(Q,T),use('mul_comm',T,Q),dvdMul(mk,Q,T,witness(u,'hyp')))
const atJ=dvdMul(mj,T,Q,invoke([d],[lt(d,k)],divides(modulus(c,d),T),[j],
  [strict(j,k,unsucc(j,k))]))
const combine=witness(joined,gen(j,intro(
  rw(jump(M,joined),mul(T,Q),use('rp_join_jump',M,w,b),
    cases(divides(mj,mul(T,Q)),eq(j,k),rw(j,k,'hyp',atK),atJ)))))
const corrected=k=>ex(w,correction(c,i,w,k))
const property=k=>imp(le(k,i),corrected(k))
const initial=intro(witness(0,gen(j,intro(absurd(conflict(j,0,'hyp',zero(j)))))))
const extend=intro(obtain(w,correction(c,i,w,k),mp(le(k,i),'hyp',weaken(k,i)),
  obtainAll([u,b],eq(mul(mk,u),Q),apply('rp_adjust_pair',[c,i,i,k],['hyp','hyp',refl(i)]),combine)))
lemma('rp_adjust',[c,i],[lt(0,c),covers(c,i)],corrected(i),
  have(all(k,property(k)),induct(k,initial,extend),mp(le(i,i),spec(k,property(k),i),refl(i))))
