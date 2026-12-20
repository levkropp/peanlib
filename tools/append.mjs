// Extend an arbitrary β-code without a bound or divisibility premise on
// its original stride. All witnesses, including the new stride, are in PA.
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,
  intro,intros,mp,ap,pack,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,
  via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr} from './calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,prev,succLe,opposite,conflict,strict,ne,
  ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelLt,cancelMulLt,
  posSucc,posPred,posMul} from './order.mjs'
import {modulus,entry,decomposition,divides} from './sequence.mjs'
import {covers,jump,correction,dvdMul,leMul} from './adjust.mjs'
import {readEntry} from './entry.mjs'

export function prefix(a,b,z,c,n){
  const [j,x]=vars('index value')
  return every([j,x],impl(lt(j,n),entry(a,b,j,x),entry(z,c,j,x)))
}
export function copyEntry(a,b,z,c,n,j,x,p,q,d){
  const [l,y]=vars('oldIndex oldValue')
  return invoke([l,y],[lt(l,n),entry(a,b,l,y)],entry(z,c,l,y),[j,x],[p,q],d)
}
export const appendParts=(a,b,n,y,z,c)=>[entry(z,c,n,y),prefix(a,b,z,c,n)]
export const appendCode=(a,b,n,y,z,c,body)=>obtainAll([z,c],and(...appendParts(a,b,n,y,z,c)),
  use('beta_append',a,b,n,y),unpack(appendParts(a,b,n,y,z,c),'hyp',body))
const [a,b,c,z,n,i,j,x,y,k,q,d,u,w,h,t]=vars('code stride scale new n index j x value k quotient d u correction h t')
const m=modulus(c,j),M=modulus(c,i)
const dq=ex(q,decomposition(z,m,x,q))

// Moving the code by a multiple of a modulus preserves its remainder.
lemma('rp_shift_entry',[z,c,j,x,d],[entry(z,c,j,x),divides(m,d)],entry(add(z,d),c,j,x),
  pack(left(dq),obtain(q,decomposition(z,m,x,q),right(lt(x,m)),
    obtain(u,eq(mul(m,u),d),'hyp',witness(add(q,u),
      rw(z,add(mul(q,m),x),'hyp',rw(d,mul(m,u),sym())))))))

// At i add (1+Mw)((M−1)z+y). The quotient of the new code by M
// is w((M−1)z+y)+z. Earlier cells see no change.
const delta=(t,z,y)=>add(mul(t,z),y)
const bump=(t,z,y,w)=>mul(jump(s(t),w),delta(t,z,y))
lemma('rp_bump_formula',[t,z,y,w],[],decomposition(add(z,bump(t,z,y,w)),s(t),y,
  add(mul(w,delta(t,z,y)),z)),'ring')
const stride=mul(s(i),c),D=bump(stride,z,y,w),next=add(z,D)
const bounded=trans(c,mul(1,c),stride,fromEq(c,mul(1,c),sym(use('one_mul',c))),
  times(1,s(i),c,c,posSucc(i),refl(c)))
const here=pack(succLe(y,stride,trans(y,c,stride,'hyp',bounded)),
  witness(add(mul(w,delta(stride,z,y)),z),use('rp_bump_formula',stride,z,y,w)))
const old=gens([j,x],intros(2,apply('rp_shift_entry',[z,c,j,x,D],['hyp',
  dvdMul(m,jump(M,w),delta(stride,z,y),invoke([k],[lt(k,i)],divides(modulus(c,k),jump(M,w)),[j]))])))
lemma('rp_splice',[z,c,i,y],[lt(0,c),covers(c,i),le(y,c)],
  ex(t,and(entry(t,c,i,y),prefix(z,c,t,c,i))),
  obtain(w,correction(c,i,w,i),apply('rp_adjust',[c,i]),witness(next,both(here,old))))
// Re-encode a previous prefix using a new, sufficiently large stride.
const fits=(i,n)=>gen(d,intros(2,invoke([u],[lt(0,u),le(u,n)],divides(u,c),[d],
  ['hyp',trans(d,i,n)])))
const orig=i=>ex(z,prefix(a,b,z,c,i))
const empty=intro(witness(0,gens([j,x],intros(2,absurd(conflict(j,0,'hyp',zero(j)))))))
const same=change(t=>entry(h,c,i,t),y,x,apply('rp_entry_single',[a,b,i,y,x]),'hyp')
const latest=rw(j,i,'hyp',have(entry(a,b,i,x),rw(i,j,sym(),'hyp'),same))
const earlier=have(lt(j,i),strict(j,i,unsucc(j,i)),
  copyEntry(z,c,h,c,i,j,x,'hyp',copyEntry(a,b,z,c,i,j,x)))
const splice=[entry(h,c,i,y),prefix(z,c,h,c,i)]
const upto=witness(h,gens([j,x],intros(2,cases(entry(h,c,j,x),eq(j,i),latest,earlier))))
const nextEntry=obtain(y,entry(a,b,i,y),readEntry(a,b,i),
  obtain(h,and(...splice),apply('rp_splice',[z,c,i,y],['hyp',fits(i,n),
    trans(y,a,c,apply('rp_entry_bound',[a,b,i,y]))]),unpack(splice,'hyp',upto)))
const advance=intro(have(le(i,n),weaken(i,n),
  obtain(z,prefix(a,b,z,c,i),mp(le(i,n),'hyp'),nextEntry)))
const uptoN=i=>imp(le(i,n),orig(i))
lemma('rp_recode',[a,b,n,c],[lt(0,c),covers(c,n),le(a,c)],orig(n),
  have(all(i,uptoN(i)),induct(i,empty,advance),mp(le(n,n),spec(i,uptoN(i),n),refl(n))))

const B=add(a,y)
const scale=[lt(0,c),covers(c,n),le(B,c)]
const end=[entry(h,c,n,y),prefix(z,c,h,c,n)]
const compose=gens([j,x],intros(2,copyEntry(z,c,h,c,n,j,x,'hyp',copyEntry(a,b,z,c,n,j,x))))
const finish=obtain(z,prefix(a,b,z,c,n),apply('rp_recode',[a,b,n,c],
  ['hyp','hyp',trans(a,B,c,witness(y,'rfl'))]),
  obtain(h,and(...end),apply('rp_splice',[z,c,n,y],['hyp','hyp',trans(y,B,c,witness(a,use('add_comm',y,a)))]),
    unpack(end,'hyp',witnesses([h,c],pack('hyp',compose)))))
lemma('beta_append',[a,b,n,y],[],exists([z,c],and(...appendParts(a,b,n,y,z,c))),
  obtain(c,conj(...scale),use('rp_scale',B,n),unpack(scale,'hyp',finish)))
