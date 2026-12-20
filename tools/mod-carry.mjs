import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,
  intro,intros,mp,ap,pack,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,
  via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr} from './calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,prev,succLe,opposite,conflict,strict,ne,
  ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelLt,cancelMulLt,
  posSucc,posPred,posMul} from './order.mjs'
import {modEq as M,sub,remainder as R,division as D,quotient as Q} from './graphs.mjs'
import {divides as dvd} from './sequence.mjs'
import {pos,iff,factor,forward,reverse,contradict,dvdLE,addCan} from './divisibility.mjs'
import {subEq,subZero} from './truncated.mjs'
import {rzero,qzero,lowerQ,upperQ,toQuot} from './division.mjs'
import {mtrans,msym,changeM,sameMod} from './modular.mjs'
import {identity,readQ,readR,sameRemainder,remBound,residuesEqual} from './mod-order.mjs'

const [a,b,m,x,y,z,p,q,r,k,u,w,t,j]=vars(
  'a b divisor remainderA remainderB result quotientA quotientB residue carry first second temporary j')
const total=add(a,b),parts=add(x,y),floors=add(p,q),next=add(floors,1)
const hx=R(a,m,x),hy=R(b,m,y),hp=Q(a,m,p),hq=Q(b,m,q)
const en=eq(x,0)
lemma('remainder_le',[a,m,x],[hx],le(x,a),
  readQ(a,m,p,witness(mul(m,p),via(add(mul(m,p),x),'ring',identity(a,m,p,x)))))
lemma('remainder_eq_zero_iff_dvd',[a,m,x],[hx],iff(en,dvd(m,a)),
  both(intro(apply('mod_eq_zero_dvd',[m,a],[change(t=>M(m,a,t),x,0,'hyp',
    msym(m,x,a,sameRemainder(a,m,x)))])),intro(readR(0,m,r,
    via(r,residuesEqual(m,a,0,x,r,apply('dvd_mod_eq_zero_nat',[m,a])),apply('remainder_zero',[m,r]))))))
const vanishes=(a,x,d,h)=>reverse(eq(x,0),dvd(m,a),apply('remainder_eq_zero_iff_dvd',[a,m,x],[h]),d)
const factorOf=(a,x,d,h)=>forward(eq(x,0),dvd(m,a),apply('remainder_eq_zero_iff_dvd',[a,m,x],[h]),d)

const split=via(add(add(mul(m,p),x),add(mul(m,q),y)),'ring',
  add(a,add(mul(m,q),y)),congr(t,add(t,add(mul(m,q),y)),add(mul(m,p),x),a,identity(a,m,p,x)),
  congr(t,add(a,t),add(mul(m,q),y),b,identity(b,m,q,y)))
lemma('division_add_without_carry',[a,b,m,x,y,p,q],[hx,hy,hp,hq,lt(parts,m)],
  D(total,m,floors,parts),both('hyp',split))
const belowDouble=plusLt(x,m,y,m,remBound(a,m,x),weaken(y,m,remBound(b,m,y)))
const gapEq=eq(add(m,k),parts)
const smallK=cancelLt(k,m,m,change(t=>lt(t,add(m,m)),parts,add(k,m),
  via(add(m,k),sym(),'ring'),belowDouble))
const newSplit=via(add(mul(m,floors),add(m,k)),'ring',
  add(mul(m,floors),parts),congr(t,add(mul(m,floors),t),add(m,k),parts),split)
lemma('division_add_with_carry',[a,b,m,x,y,p,q,k],[hx,hy,hp,hq,lt(0,m),gapEq],
  D(total,m,next,k),both(smallK,newSplit))
const noCarry=apply('division_add_without_carry',[a,b,m,x,y,p,q])
const carry=apply('division_add_with_carry',[a,b,m,x,y,p,q,k])
const readQuotients=d=>readQ(a,m,p,readQ(b,m,q,d))
const readRemainders=d=>readR(a,m,x,readR(b,m,y,d))
const remCondition=rel=>every([u,w],impl(R(a,m,u),R(b,m,w),rel(add(u,w))))
const takeRem=rel=>invoke([u,w],[R(a,m,u),R(b,m,w)],rel(add(u,w)),[x,y])
const small=t=>lt(t,m),large=t=>le(m,t)
const withRem=(rel,d)=>have(rel(parts),takeRem(rel),d)
const remArgs=[R(total,m,z),hx,hy]
const remEq=(v,r,p)=>apply('remainder_unique',[total,m,z,r],['hyp',
  apply('division_remainder',[total,m,v,r],[p])])
const sumMod=(id,rel,target,script)=>lemma(id,[a,b,m],[remCondition(rel)],
  every([z,x,y],impl(...remArgs,target)),gens([z,x,y],intros(3,withRem(rel,script))))
sumMod('nat_add_mod_of_add_mod_lt',small,eq(z,parts),readQuotients(remEq(floors,parts,noCarry)))
const plusZero=via(add(z,0),congr(t,add(z,t),m,0),z,'ring',total,rzero(total,m,z),
  add(x,b),congr(t,add(t,b),a,x,sym(rzero(a,m,x))),congr(t,add(x,t),b,y,sym(rzero(b,m,y))))
const plusMod=via(add(k,m),congr(t,add(t,m),z,k,remEq(next,k,carry)),add(m,k),'ring','hyp')
sumMod('nat_add_mod_add_of_le_add_mod',large,eq(add(z,m),parts),
  cases(eq(add(z,m),parts),eq(m,0),plusZero,
    have(lt(0,m),pos(m),gap(k,m,parts,readQuotients(plusMod)))))

const sumQuot=(id,hs,target,d)=>lemma(id,[a,b,m],hs,
  every([z,p,q],impl(Q(total,m,z),hp,hq,target)),gens([z,p,q],intros(3,d)))
const quotEq=(v,r,d)=>apply('quotient_unique',[total,m,z,v],['hyp',
  apply('division_quotient',[total,m,v,r],[d])])
const zeroQuot=via(0,qzero(total,m,z),add(0,0),'ring',
  add(p,0),congr(t,add(t,0),0,p,sym(qzero(a,m,p))),congr(t,add(p,t),0,q,sym(qzero(b,m,q))))
const same=eq(z,floors)
sumQuot('nat_add_div_eq_of_add_mod_lt',[remCondition(small)],same,
  readRemainders(withRem(small,quotEq(floors,parts,noCarry))))
sumQuot('nat_add_div_eq_of_le_mod_add_mod',[remCondition(large),lt(0,m)],eq(z,next),
  readRemainders(withRem(large,gap(k,m,parts,quotEq(next,k,carry)))))
const ifDivides=(d,proof)=>sumQuot('nat_add_div_of_dvd_'+d,[dvd(m,d==='right'?a:b)],same,
  cases(same,eq(m,0),zeroQuot,readRemainders(have(small(parts),proof,quotEq(floors,parts,noCarry)))))
ifDivides('right',change(t=>lt(t,m),y,parts,via(add(0,y),'ring',
  congr(t,add(t,y),0,x,sym(vanishes(a,x)))),remBound(b,m,y,pos(m))))
ifDivides('left',change(t=>lt(t,m),x,parts,via(add(x,0),'ring',
  congr(t,add(x,t),0,y,sym(vanishes(b,y)))),remBound(a,m,x,pos(m))))
const sumLower=convert(mul(m,floors),total,add(mul(m,p),mul(m,q)),total,
  plus(mul(m,p),a,mul(m,q),b,lowerQ(a,m,p),lowerQ(b,m,q)))
lemma('nat_add_div_le_add_div',[a,b,m,p,q,z],[hp,hq,Q(total,m,z)],le(floors,z),
  cases(le(floors,z),eq(m,0),fromEq(floors,z,sym(zeroQuot)),toQuot(total,m,z,floors,sumLower,pos(m))))
const ap1=mul(m,s(p)),bq1=mul(m,s(q)),bound=add(ap1,bq1)
const sumUpper=change(t=>lt(total,t),bound,mul(m,s(next)),'ring',
  plusLt(a,ap1,b,bq1,upperQ(a,m,p,pos(m)),weaken(b,bq1,upperQ(b,m,q,pos(m)))))
const overshoot=trans(mul(m,s(next)),mul(m,z),total,times(m,m,s(next),z,refl(m)),lowerQ(total,m,z))
lemma('nat_add_div_le_div_add_div_add_one',[a,b,m,z,p,q],[Q(total,m,z),hp,hq],le(z,next),
  cases(le(z,next),eq(m,0),witness(1,congr(t,add(t,1),z,floors,zeroQuot)),
    notLt(next,z,intro(conflict(total,mul(m,s(next)),sumUpper,overshoot)))))

const noSum=via(z,sym(remEq(floors,parts,noCarry)),vanishes(total,z))
const partialZero=eqLE(x,0,trans(x,parts,0,witness(y),fromEq(parts,0,noSum)),zero(x))
lemma('nat_le_mod_add_mod_of_dvd_add_of_not_dvd',[a,b,m],[dvd(m,total),neg(dvd(m,a))],
  every([x,y],impl(hx,hy,large(parts))),gens([x,y],intros(2,notLt(parts,m,intro(readQuotients(readR(total,m,z,mp(dvd(m,a),'hyp',
    factorOf(a,x,partialZero)))))))))

// Subtracting no more than the remainder leaves the quotient unchanged.
const subArgs=[hx,sub(x,b,y),sub(a,b,k),R(k,m,z)]
const before=trans(b,x,a,'hyp',apply('remainder_le',[a,m,x]))
const smaller=leLt(y,x,m,apply('sub_le',[x,b,y]),remBound(a,m,x,pos(m)))
const updated=addCan(add(mul(m,p),y),k,b,
  via(add(mul(m,p),add(b,y)),'ring',
    add(mul(m,p),x),congr(t,add(mul(m,p),t),add(b,y),x,subEq(x,b,y)),
    a,identity(a,m,p,x),sym(subEq(a,b,k,before))))
const zeroSub=via(k,apply('sub_unique',[a,b,y,k],[
  change(t=>sub(t,b,y),x,a,rzero(a,m,x),'hyp')]),sym(rzero(k,m,z)))
lemma('nat_mod_sub_of_le',[a,b,m],[all(u,imp(R(a,m,u),le(b,u)))],
  every([x,y,k,z],impl(...subArgs,eq(y,z))),
  gens([x,y,k,z],intros(4,have(le(b,x),invoke([u],[R(a,m,u)],le(b,u),[x]),
    cases(eq(y,z),eq(m,0),zeroSub,readQ(a,m,p,
      apply('remainder_unique',[k,m,y,z],[apply('division_remainder',[k,m,p,y],
        [both(smaller,updated)])])))))))
