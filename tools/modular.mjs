import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,
  intro,intros,mp,ap,pack,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,
  via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr} from './calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,prev,succLe,opposite,conflict,strict,ne,
  ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelLt,cancelMulLt,
  posSucc,posPred,posMul} from './order.mjs'
import {modEq as M,sub,remainder as R,quotient as Q} from './graphs.mjs'
import {divides as dvd} from './sequence.mjs'
import {pos,iff,factor,addCan,addRightCan,contradict,dvdLE} from './divisibility.mjs'
import {subEq,subZero} from './truncated.mjs'
import {qzero,rzero,openR,sameR} from './division.mjs'

// m | (a-b), expressed without integer subtraction. Equal remainders
// correspond to two ordinary multiples balancing the two sides.
const [m,a,b,c,d,e,k,u,w,x,y,z,t,h,g,j]=vars('modulus a b c d e factor u w x y z temporary h g j')
const offset=(a,u,m)=>add(a,mul(m,u))
export const balance=(m,a,b,u,w)=>eq(offset(a,u,m),offset(b,w,m))
export const unpackMod=(m,a,b,u,w,body,p='hyp')=>obtainAll([u,w],balance(m,a,b,u,w),p,body)
const pair=(u,w,p='ring')=>witnesses([u,w],p)
const lift=(f,a,b,p)=>congr(t,f(t),a,b,p)
const sides=(L,R,f,p)=>via(f(L),'ring',f(R),lift(f,L,R,p),'ring')
const self=(m,a)=>use('nat_mod_eq_refl',m,a)
export const msym=(m,a,b,p)=>apply('nat_mod_eq_symm',[m,a,b],[p])
export const mtrans=(m,a,b,c,p,q)=>apply('nat_mod_eq_trans',[m,a,b,c],[p,q])
export const changeM=(m,a,b,c,d,p='hyp',l='ring',r='ring')=>
  change(t=>M(m,a,t),d,b,r,change(t=>M(m,t,d),c,a,l,p))
export const sameMod=(m,a,b,h)=>change(t=>M(m,a,t),a,b,h,self(m,a))
const A=offset(a,u,m),B=offset(b,w,m),C=offset(b,x,m),D=offset(c,y,m)
lemma('nat_mod_eq_refl',[m,a],[],M(m,a,a),pair(0,0,'rfl'))
lemma('nat_mod_eq_rfl',[m,a],[],M(m,a,a),self(m,a))
lemma('nat_mod_eq_symm',[m,a,b],[M(m,a,b)],M(m,b,a),unpackMod(m,a,b,u,w,pair(w,u,sym())))
lemma('nat_mod_eq_trans',[m,a,b,c],[M(m,a,b),M(m,b,c)],M(m,a,c),
  unpackMod(m,a,b,u,w,unpackMod(m,b,c,x,y,
    pair(add(u,x),add(w,y),via(add(A,mul(m,x)),'ring',add(B,mul(m,x)),congr(t,add(t,mul(m,x)),A,B),
      add(C,mul(m,w)),'ring',add(D,mul(m,w)),congr(t,add(t,mul(m,w)),C,D),'ring')))))
lemma('nat_mod_eq_comm',[m,a,b],[],iff(M(m,a,b),M(m,b,a)),
  both(intro(msym(m,a,b)),intro(msym(m,b,a))))
lemma('dvd_mod_eq_zero_nat',[m,a],[dvd(m,a)],M(m,a,0),
  factor(m,a,u,pair(0,u,via(a,'ring',mul(m,u),sym(),'ring'))))
lemma('dvd_zero_mod_eq_nat',[m,a],[dvd(m,a)],M(m,0,a),
  msym(m,a,0,apply('dvd_mod_eq_zero_nat',[m,a])))
lemma('mod_eq_zero_dvd',[m,a],[M(m,a,0)],dvd(m,a),
  unpackMod(m,a,0,u,w,apply('dvd_remove_right',[m,a,mul(m,u)],[
    witness(u,'rfl'),witness(w,via(offset(0,w,m),'ring',sym()))])))
lemma('nat_mod_eq_zero_iff_dvd',[m,a],[],iff(M(m,a,0),dvd(m,a)),
  both(use('mod_eq_zero_dvd',m,a),use('dvd_mod_eq_zero_nat',m,a)))
lemma('nat_mod_eq_modulus_mul_add',[m,a,b],[],M(m,add(mul(m,a),b),b),pair(0,a))
lemma('nat_modulus_mod_eq_zero',[m],[],M(m,m,0),pair(0,1))
lemma('nat_mod_eq_one',[a,b],[],M(1,a,b),pair(b,a))
lemma('nat_mod_eq_zero_iff',[a,b],[],iff(M(0,a,b),eq(a,b)),
  both(intro(unpackMod(0,a,b,u,w,via(offset(a,u,0),'ring',offset(b,w,0),'hyp','ring'))),
    intro(sameMod(0,a,b,'hyp'))))

lemma('nat_mod_eq_of_dvd',[m,k,a,b],[dvd(m,k),M(k,a,b)],M(m,a,b),
  factor(m,k,j,unpackMod(k,a,b,u,w,pair(mul(j,u),mul(j,w),
    via(offset(a,u,mul(m,j)),'ring',offset(a,u,k),congr(t,offset(a,u,t),mul(m,j),k),
      offset(b,w,k),'hyp',offset(b,w,mul(m,j)),congr(t,offset(b,w,t),k,mul(m,j),sym()),'ring')))))
for(const [side,f] of [['left',a=>mul(k,a)],['right',a=>mul(a,k)]]){
  const goal=M(m,f(a),f(b)),shifted=M(f(m),f(a),f(b))
  lemma('nat_mod_eq_mul_'+side+'_prime',[m,a,b,k],[M(m,a,b)],shifted,
    unpackMod(m,a,b,u,w,pair(u,w,sides(A,B,f))))
  lemma('nat_mod_eq_mul_'+side,[m,a,b,k],[M(m,a,b)],goal,
    unpackMod(m,a,b,u,w,pair(mul(k,u),mul(k,w),sides(A,B,f))))
  lemma('nat_mod_eq_of_mul_'+side,[m,a,b,k],[M(f(m),a,b)],M(m,a,b),
    apply('nat_mod_eq_of_dvd',[m,f(m),a,b],[witness(k)]))
}
const combine=(op,name)=>mtrans(m,op(a,c),op(b,c),op(b,d),
  apply('nat_mod_eq_'+name+'_right',[m,a,b,c]),apply('nat_mod_eq_'+name+'_left',[m,c,d,b]))
lemma('nat_mod_eq_mul',[m,a,b,c,d],[M(m,a,b),M(m,c,d)],M(m,mul(a,c),mul(b,d)),combine(mul,'mul'))
for(const [side,f] of [['left',a=>add(k,a)],['right',a=>add(a,k)]]){
  lemma('nat_mod_eq_add_'+side,[m,a,b,k],[M(m,a,b)],M(m,f(a),f(b)),
    unpackMod(m,a,b,u,w,pair(u,w,sides(A,B,f))))
  lemma('nat_mod_eq_add_'+side+'_cancel_prime',[m,a,b,k],[M(m,f(a),f(b))],M(m,a,b),
    unpackMod(m,f(a),f(b),u,w,pair(u,w,addCan(A,B,k,
      via(offset(f(a),u,m),'ring',offset(f(b),w,m),'hyp','ring')))))
}
const sumM=M(m,add(a,c),add(b,d))
lemma('nat_mod_eq_add',[m,a,b,c,d],[M(m,a,b),M(m,c,d)],sumM,combine(add,'add'))
lemma('nat_mod_eq_add_left_cancel',[m,a,b,c,d],[M(m,a,b),sumM],M(m,c,d),
  apply('nat_mod_eq_add_left_cancel_prime',[m,c,d,b],[
    mtrans(m,add(b,c),add(a,c),add(b,d),apply('nat_mod_eq_add_right',[m,b,a,c],[msym(m,a,b)]))]))
lemma('nat_mod_eq_add_right_cancel',[m,a,b,c,d],[M(m,c,d),sumM],M(m,a,b),
  apply('nat_mod_eq_add_right_cancel_prime',[m,a,b,d],[
    mtrans(m,add(a,d),add(a,c),add(b,d),apply('nat_mod_eq_add_left',[m,d,c,a],[msym(m,c,d)]))]))
lemma('nat_mod_eq_add_iff_left',[m,a,b,c,d],[M(m,a,b)],iff(sumM,M(m,c,d)),
  both(intro(apply('nat_mod_eq_add_left_cancel',[m,a,b,c,d])),intro(apply('nat_mod_eq_add',[m,a,b,c,d]))))
lemma('nat_mod_eq_add_iff_right',[m,a,b,c,d],[M(m,c,d)],iff(sumM,M(m,a,b)),
  both(intro(apply('nat_mod_eq_add_right_cancel',[m,a,b,c,d])),intro(apply('nat_mod_eq_add',[m,a,b,c,d]))))
