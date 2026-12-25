import {helpers as prior} from './bit-helpers.mjs'
import {entries,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,all,every,ex,gens,gen,intro,intros,mp,both,left,right,unpack,obtain,witness,via,sym,rw,lemma,apply,use,have,invoke,spec,cases,absurd,induct,congr} from '../../tools/calculus.mjs'
import {refl,zero,plus,times,weaken,change,convert,ltLe,leLt,posSucc,posPred,succLe,strict,unsucc,notLt,eqLE,ne,conflict,fromEq,notLe,trans,timesLt,plusLt,cancel,prev} from '../../tools/order.mjs'
import {power as P,sub as S,quotient as Q,remainder as R,log as L} from '../../tools/graphs.mjs'
import {readPower,samePower} from '../../tools/recursion.mjs'
import {powPos} from '../../tools/fact.mjs'
import {onePower,nextPower,sumPower} from '../../tools/power.mjs'
import {readSub,readQ} from '../../tools/log-division.mjs'
import {readR} from '../../tools/mod-order.mjs'
import {readLog} from '../../tools/logarithm.mjs'
import {pos} from '../../tools/divisibility.mjs'
import {nonzero} from '../../tools/prime.mjs'
import {openQ} from '../../tools/division.mjs'
const [b,m,n,k,p,q,a,x,y,z,d,t,u,r,w,j,c,l]=vars('fillB fillM fillN fillK fillP fillQ fillA fillX fillY fillZ fillD fillT fillU fillR fillW fillJ fillC fillL')
const vv=v('substitutionArg'),zz=v('powerOutArg')
const A=(b,m,p)=>mul(add(m,b),p)
const posP=(k,p)=>powPos(2,k,p,posSucc(1),'hyp')
const oneLeP=(k,p)=>posP(k,p)
const bLeA=(b,m,k,p)=>trans(b,add(m,b),A(b,m,p),convert(b,add(m,b),add(0,b),add(m,b),plus(0,m,b,b,zero(m),refl(b))),convert(add(m,b),A(b,m,p),mul(add(m,b),1),A(b,m,p),times(add(m,b),add(m,b),1,p,refl(add(m,b)),oneLeP(k,p))))
const fillEq=(b,m,k,p,z)=>apply('sub_add_cancel',[A(b,m,p),b,z],['hyp',bLeA(b,m,k,p)])
const pEq=(k,p,q)=>samePower(2,k,p,q,'hyp','hyp')
const powAdd=(n,k,p,q,a)=>samePower(2,add(n,k),a,mul(p,q),'hyp',sumPower(2,n,k,p,q,'hyp','hyp'))
const falseFill=via(A(0,m,p),apply('sub_zero',[A(0,m,p),x]),mul(m,p),'ring',congr(vv,mul(m,vv),p,q,pEq(n,p,q)))
lemma('scope_bit_fill_false',[m,n],[],every([p,x,q],impl(P(2,n,p),S(A(0,m,p),0,x),P(2,n,q),eq(x,mul(m,q)))),gens([p,x,q],intros(3,falseFill)))
const trueFill=via(add(1,x),'ring',A(1,m,p),fillEq(1,m,n,p,x),congr(vv,mul(add(m,1),vv),p,q,pEq(n,p,q)))
lemma('scope_bit_fill_true',[m,n],[],every([p,x,q],impl(P(2,n,p),S(A(1,m,p),1,x),P(2,n,q),eq(add(x,1),A(1,m,q)))),gens([p,x,q],intros(3,trueFill)))
const fillGoal=(b,m,n)=>{const [p,x]=vars('fillResultP fillResultX');return every([p,x],impl(P(2,n,p),S(A(b,m,p),b,x),eq(x,0)))}
const bLtA=(b,m,n,p)=>ltLe(b,add(m,b),A(b,m,p),convert(s(b),add(m,b),s(add(0,b)),add(m,b),plusLt(0,m,b,b,pos(m),refl(b))),convert(add(m,b),A(b,m,p),mul(add(m,b),1),A(b,m,p),times(add(m,b),add(m,b),1,p,refl(add(m,b)),posP(n,p))))
const contradictionNZ=(b,m,n,p,x,ltEq)=>conflict(b,A(b,m,p),ltEq,fromEq(A(b,m,p),b,via(add(b,x),sym(fillEq(b,m,n,p,x)),rw(x,0,'hyp'))))
const fillNonzero=readPower(2,n,p,readSub(A(b,m,p),b,x,have(eq(x,0),invoke([u,t],[P(2,n,u),S(A(b,m,u),b,t)],eq(t,0),[p,x]),contradictionNZ(b,m,n,p,x,bLtA(b,m,n,p)))))
lemma('scope_bit_fill_ne_zero',[b,m,n],[le(b,1),neg(eq(m,0)),fillGoal(b,m,n)],'bot',fillNonzero)
const twoLePow=apply('power_mono_exponent',[2,1,n,2,p],[posSucc(1),pos(n),onePower(2),'hyp'])
const pLeA=convert(p,A(1,m,p),mul(1,p),A(1,m,p),times(1,add(m,1),p,p,convert(1,add(m,1),add(0,1),add(m,1),plus(0,m,1,1,zero(m),refl(1))),refl(p)))
const trueNonzero=readPower(2,n,p,readSub(A(1,m,p),1,x,have(eq(x,0),invoke([u,t],[P(2,n,u),S(A(1,m,u),1,t)],eq(t,0),[p,x]),contradictionNZ(1,m,n,p,x,ltLe(1,p,A(1,m,p),twoLePow,pLeA)))))
lemma('scope_bit_fill_true_ne_zero',[m,n],[neg(eq(n,0)),fillGoal(1,m,n)],'bot',trueNonzero)
const yFix=via(add(b,y),'ring',fillEq(b,m,n,p,y))
const addInputEq=via(mul(A(b,m,p),q),congr(vv,mul(vv,q),add(y,b),A(b,m,p),yFix),mul(add(m,b),mul(p,q)),'ring',congr(vv,mul(add(m,b),vv),mul(p,q),a,sym(powAdd(n,k,p,q,a))))
const addFill=apply('sub_unique',[A(b,m,a),b,x,z],['hyp',change(t=>S(t,b,z),mul(add(y,b),q),A(b,m,a),addInputEq,'hyp')])
lemma('scope_bit_fill_add',[b,m,n,k],[le(b,1)],every([a,x,p,y,q,z],impl(P(2,add(n,k),a),S(A(b,m,a),b,x),P(2,n,p),S(A(b,m,p),b,y),P(2,k,q),S(A(b,y,q),b,z),eq(x,z))),gens([a,x,p,y,q,z],intros(6,addFill)))
const diffEq=apply('sub_add_cancel',[n,k,d])
const pTimesQ=powAdd(d,k,p,q,a)
const fullPower=change(t=>P(2,t,a),n,add(d,k),via(add(k,d),sym(diffEq),'ring'),'hyp')
const powDivExact=samePower(2,add(d,k),a,mul(p,q),fullPower,sumPower(2,d,k,p,q,'hyp','hyp'))
const leftFillEq=fillEq(b,m,d,p,x)
const rightFillEq=fillEq(b,m,n,a,y)
const qPred=posPred(q,posP(k,q))

const bothPlus=via(A(b,m,a),via(add(b,y),'ring',rightFillEq),mul(add(m,b),mul(p,q)),congr(vv,mul(add(m,b),vv),a,mul(p,q),powDivExact),mul(A(b,m,p),q),'ring',mul(add(b,x),q),congr(vv,mul(vv,q),A(b,m,p),add(b,x),sym(leftFillEq)),rw(q,s(t),'hyp'))
const yEq=eqLE(y,add(mul(q,x),mul(b,t)),cancel(y,add(mul(q,x),mul(b,t)),b,fromEq(add(y,b),add(add(mul(q,x),mul(b,t)),b),bothPlus)),cancel(add(mul(q,x),mul(b,t)),y,b,fromEq(add(add(mul(q,x),mul(b,t)),b),add(y,b),sym(bothPlus))))
const rLt=change(v=>lt(mul(b,t),v),s(t),q,sym(),leLt(mul(b,t),t,s(t),convert(mul(b,t),t,mul(b,t),mul(1,t),times(b,1,t,t,'hyp',refl(t))),refl(s(t))))
const fillQ=apply('division_quotient',[y,q,x,mul(b,t)],[both(rLt,sym(yEq))])
const fillSub=obtain(t,eq(q,s(t)),qPred,apply('quotient_unique',[y,q,x,z],[fillQ,'hyp']))
lemma('scope_bit_fill_sub',[b,m,n,k],[le(b,1),le(k,n)],every([d,p,x,a,y,q,z],impl(S(n,k,d),P(2,d,p),S(A(b,m,p),b,x),P(2,n,a),S(A(b,m,a),b,y),P(2,k,q),Q(y,q,z),eq(x,z))),gens([d,p,x,a,y,q,z],intros(7,fillSub)))
const directQ=apply('division_quotient',[mul(m,a),q,mul(m,p),0],[both(posP(k,q),via(mul(m,mul(p,q)),'ring',congr(vv,mul(m,vv),mul(p,q),a,sym(powDivExact))))])
lemma('scope_bit_shift_sub',[m,n,k],[le(k,n)],every([d,p,a,q,z],impl(S(n,k,d),P(2,d,p),P(2,n,a),P(2,k,q),Q(mul(m,a),q,z),eq(mul(m,p),z))),gens([d,p,a,q,z],intros(5,apply('quotient_unique',[mul(m,a),q,mul(m,p),z],[directQ,'hyp']))))
const ltShiftP=(n,k)=>{const p=v('bound');return all(p,imp(P(2,k,p),lt(n,p)))}
const ltShift=readPower(2,n,p,change(t=>lt(mul(m,q),t),mul(p,q),a,sym(powAdd(n,k,p,q,a)),timesLt(m,p,q,q,invoke([u],[P(2,n,u)],lt(m,u),[p]),posP(k,q),refl(q))))
lemma('scope_bit_shift_lt',[m,n,k],[ltShiftP(m,n)],every([q,a],impl(P(2,k,q),P(2,add(n,k),a),lt(mul(m,q),a))),gens([q,a],intros(2,ltShift)))
export const helpers=[...prior,...[...entries].filter(([id,r])=>id.startsWith('scope_bit_fill_')||id.startsWith('scope_bit_shift_')).map(([id,r])=>[id,r.formula,r.script])]





