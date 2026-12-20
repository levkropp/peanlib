import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,
  intro,intros,mp,ap,pack,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,
  via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr} from './calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,prev,succLe,opposite,conflict,strict,ne,
  ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelLt,cancelMulLt,
  posSucc,posPred,posMul} from './order.mjs'
import {modEq as M,sub} from './graphs.mjs'
import {divides as dvd} from './sequence.mjs'
import {pos,iff,forward,reverse,contradict} from './divisibility.mjs'
import {subEq,subZero} from './truncated.mjs'
import {balance,unpackMod,msym,mtrans,sameMod,changeM} from './modular.mjs'

const [m,a,b,c,d,u,w,x,y,t,k,j]=vars('modulus a b c d left right x y temporary k j')
const self=(m,a)=>use('nat_mod_eq_refl',m,a)
const gapMod=(m,a,b,c,d,x,y)=>every([x,y],impl(sub(a,c,x),sub(b,d,y),M(m,x,y)))
const cancel=(m,a,b,c,d,x,y,p,q,l,r)=>apply('nat_mod_eq_add_left_cancel',[m,c,d,x,y],[q,
  changeM(m,add(c,x),add(d,y),a,b,p,sym(subEq(a,c,x,l)),sym(subEq(b,d,y,r)))])
const wrap=p=>gens([x,y],intros(2,p))
const matched=(m,a,b,c,d,x,y,p,q)=>{
  const l=le(c,a),r=le(d,b)
  const zero=(a,c,x,h)=>subZero(a,c,x,opposite(c,a,h))
  return cases(M(m,x,y),l,cancel(m,a,b,c,d,x,y,p,q,'hyp',forward(l,r)),
    sameMod(m,x,y,via(0,zero(a,c,x,'hyp'),
      sym(zero(b,d,y,intro(mp(l,'hyp',reverse(l,r))))))))
}
for(const weak of [true,false]){
  const conditions=(a,b,c,d)=>weak?[iff(le(c,a),le(d,b))]:[le(c,a),le(d,b)]
  const subCase=(a,b,c,d,p,q)=>wrap(weak?matched(m,a,b,c,d,x,y,p,q):cancel(m,a,b,c,d,x,y,p,q))
  const end=weak?'_prime':''
  lemma('nat_mod_eq_sub'+end,[m,a,b,c,d],[...conditions(a,b,c,d),M(m,a,b),M(m,c,d)],
    gapMod(m,a,b,c,d,x,y),subCase(a,b,c,d))
  lemma('nat_mod_eq_sub_left'+end,[m,a,b,c],[...conditions(a,a,b,c),M(m,b,c)],
    gapMod(m,a,a,b,c,x,y),subCase(a,a,b,c,self(m,a)))
  lemma('nat_mod_eq_sub_right'+end,[m,a,b,c],[...conditions(b,c,a,a),M(m,b,c)],
    gapMod(m,b,c,a,a,x,y),subCase(b,c,a,a,'hyp',self(m,a)))
}

export const mulCancel=(a,b,c,h='hyp',nz='hyp')=>{
  const j=v('predecessor')
  return obtain(j,eq(c,s(j)),prev(c,nz),mp(eq(mul(a,s(j)),mul(b,s(j))),use('mul_cancel_pos',a,b,j),
    change(t=>eq(mul(a,t),mul(b,t)),c,s(j),'hyp',h)))
}
for(const [side,f] of [['left',x=>mul(c,x)],['right',x=>mul(x,c)]]){
  const big=M(f(d),f(a),f(b))
  const A=add(a,mul(d,u)),B=add(b,mul(d,w))
  const e=via(add(f(a),mul(f(d),u)),'ring',add(f(b),mul(f(d),w)),'hyp','ring')
  const name='nat_mod_eq_mul_'+side+'_cancel'
  lemma(name+'_prime',[a,b,c,d],[neg(eq(c,0)),big],M(d,a,b),
    unpackMod(f(d),f(a),f(b),u,w,witnesses([u,w],mulCancel(A,B,c,e))))
  lemma(name+'_iff_prime',[a,b,c,d],[neg(eq(c,0))],iff(big,M(d,a,b)),
    both(intro(apply(name+'_prime',[a,b,c,d])),intro(apply('nat_mod_eq_mul_'+side+'_prime',[d,a,b,c]))))
}

// A balanced equality between a sum and one summand is divisibility
// of the other summand. Both orientations follow by symmetry.
export const ofDvd=(m,n,p)=>apply('dvd_mod_eq_zero_nat',[m,n],[p])
export const toDvd=(m,n,p)=>apply('mod_eq_zero_dvd',[m,n],[p])
for(const left of [true,false]){
  const side=left?'left':'right',fixed=left?a:b,gap=left?b:a,sum=add(a,b)
  const app=key=>'nat_mod_eq_add_'+side+key
  const ext=left?add(fixed,0):add(0,fixed)
  const cancel=p=>apply(app('_cancel_prime'),[m,gap,0,fixed],[changeM(m,sum,ext,sum,fixed,p)])
  const adjoin=p=>changeM(m,sum,fixed,sum,ext,apply(app(''),[m,gap,0,fixed],[ofDvd(m,gap,p)]))
  const positive='nat_add_mod_eq_'+side+'_iff'
  lemma(positive,[m,a,b],[],iff(M(m,sum,fixed),dvd(m,gap)),both(intro(toDvd(m,gap,cancel('hyp'))),intro(adjoin('hyp'))))
  lemma('nat_'+side+'_mod_eq_add_iff',[m,a,b],[],iff(M(m,fixed,sum),dvd(m,gap)),
    both(intro(toDvd(m,gap,cancel(msym(m,fixed,sum)))),intro(msym(m,sum,fixed,adjoin('hyp')))))
}

// Specialize the same transport argument on either side of a congruence.
export const transportLeft=(m,sum,a,b,p)=>both(
  intro(mtrans(m,a,sum,b,msym(m,sum,a,p))),intro(mtrans(m,sum,a,b,p)))
export const transportRight=(m,sum,a,b,p)=>both(
  intro(mtrans(m,a,sum,b,'hyp',p)),intro(mtrans(m,a,b,sum,'hyp',msym(m,sum,b,p))))
for(const [piece,term] of [['modulus',k=>m],['mul_modulus',k=>mul(k,m)],['modulus_mul',k=>mul(m,k)]]){
  const single=piece==='modulus',xs=single?[m,a,b]:[m,a,b,c]
  for(const before of [true,false]){
    const plus=(x,k)=>before?add(term(k),x):add(x,term(k))
    const row=before?piece+'_add':'add_'+piece
    const shift=(k)=>witnesses([0,single?1:k],'ring')
    const s=plus(a,b),end=single?b:c
    lemma('nat_'+row+'_mod_eq_iff',xs,[],iff(M(m,s,end),M(m,a,end)),
      transportLeft(m,s,a,end,shift(b)))
    const B=single||!before?b:c,k=before?b:c,target=plus(B,k)
    lemma('nat_mod_eq_'+row+'_iff',xs,[],iff(M(m,a,target),M(m,a,B)),
      transportRight(m,target,a,B,shift(k)))
  }
}
export const congruentDvd=(m,a,b,d,h,p,q)=>toDvd(d,b,mtrans(d,b,a,0,
  msym(d,a,b,apply('nat_mod_eq_of_dvd',[d,m,a,b],[p,h])),ofDvd(d,a,q)))
lemma('nat_mod_eq_dvd_iff',[m,a,b,d],[M(m,a,b),dvd(d,m)],iff(dvd(d,a),dvd(d,b)),
  both(intro(congruentDvd(m,a,b,d)),intro(congruentDvd(m,b,a,d,msym(m,a,b)))))
