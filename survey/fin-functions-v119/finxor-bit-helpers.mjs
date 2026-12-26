import '../../tools/proofs.mjs'
import {entries,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,ex,gens,gen,intro,intros,mp,both,left,right,unpack,obtain,witness,via,sym,rw,lemma,apply,use,have,invoke,spec,cases,absurd,induct,congr} from '../../tools/calculus.mjs'
import {refl,zero,plus,times,weaken,change,convert,ltLe,leLt,posSucc,posPred,succLe,strict,unsucc,notLt,eqLE,ne,conflict,fromEq,notLe,trans,timesLt,cancel,cancelMulLt,prev} from '../../tools/order.mjs'
import {quotient as Q,remainder as R,power as P,log as L,sub as S,modEq as M} from '../../tools/graphs.mjs'
import {onePower,zeroPower,nextPower} from '../../tools/power.mjs'
import {readPower,samePower} from '../../tools/recursion.mjs'
import {readQ,readSub} from '../../tools/log-division.mjs'
import {readR,remBound,residuesEqual,residuesCongruent} from '../../tools/mod-order.mjs'
import {pos,reverse,forward} from '../../tools/divisibility.mjs'
import {nonzero} from '../../tools/prime.mjs'
const [b,n,m,k,r,q,x,y,w,z,a,c,d,j,t,u]=vars('digit input other count rem quot out tmp pow pow2 alpha beta gamma idx goal witness')
const bit=(b,n)=>add(mul(2,n),b)
const binLt=(b,p='hyp')=>succLe(b,1,p)
const smallR=(b,h='hyp')=>apply('division_remainder',[b,2,0,b],[both(binLt(b,h),'ring')])
const smallMod=(n,r,h='hyp')=>unsucc(r,1,remBound(n,2,r,posSucc(1),h))
const bitR=(b,n,r)=>apply('remainder_unique',[bit(b,n),2,r,b],['hyp',apply('division_remainder',[bit(b,n),2,n,b],[both(binLt(b),'rfl')])])
lemma('scope_bit14_mod_two',[b,n],[le(b,1)],all(r,imp(R(bit(b,n),2,r),eq(r,b))),gen(r,intro(bitR(b,n,r))))
const bitQ=(b,n,q)=>apply('quotient_unique',[bit(b,n),2,q,n],['hyp',apply('division_quotient',[bit(b,n),2,n,b],[both(binLt(b),'rfl')])])
lemma('scope_bit14_div_two',[b,n],[le(b,1)],all(q,imp(Q(bit(b,n),2,q),eq(q,n))),gen(q,intro(bitQ(b,n,q))))
const qOne=(n,q)=>apply('quotient_unique',[n,1,q,n],['hyp',apply('division_quotient',[n,1,n,0],[both(posSucc(0),'ring')])])
lemma('scope_bit14_div_one',[n,q],[Q(n,1,q)],eq(q,n),qOne(n,q))
lemma('scope_bit14_rem_one',[],[],all(r,imp(R(1,2,r),eq(r,1))),gen(r,intro(apply('remainder_unique',[1,2,r,1],['hyp',smallR(1,refl(1))]))))
lemma('scope_bit14_rem_two',[],[],all(r,imp(R(2,2,r),eq(r,0))),gen(r,intro(apply('remainder_unique',[2,2,r,0],['hyp',apply('division_remainder',[2,2,1,0],[both(posSucc(1),'ring')])]))))
const idProd=apply('quot_rem_identity',[n,2,q,r])
lemma('scope_bit14_split_add',[n],[],every([r,q],impl(R(n,2,r),Q(n,2,q),eq(add(r,mul(2,q)),n))),gens([r,q],intros(2,via(add(mul(2,q),r),'ring',idProd))))
lemma('scope_bit14_split',[n],[],every([q,r],impl(Q(n,2,q),R(n,2,r),eq(add(mul(2,q),r),n))),gens([q,r],intros(2,idProd)))
const bEqOne=eqLE(b,1,'hyp',pos(b))

const bNotZero=intro(mp(eq(bit(b,n),0),'hyp',rw(b,0,'hyp',rw(n,0,'hyp'))))
const nBound=convert(n,bit(b,n),add(mul(1,n),0),bit(b,n),plus(mul(1,n),mul(2,n),0,b,times(1,2,n,n,weaken(1,2,refl(2)),refl(n)),zero(b)))
const bBound=convert(b,bit(b,n),add(0,b),bit(b,n),plus(0,mul(2,n),b,b,zero(mul(2,n)),refl(b)))
const nZero=apply('rp_zero_equal',[n],[change(t=>le(n,t),bit(b,n),0,'hyp',nBound)])
const bZero=apply('rp_zero_equal',[b],[change(t=>le(b,t),bit(b,n),0,'hyp',bBound)])
const forwardNe=intro(intro(eqLE(b,1,'hyp',pos(b,bNotZero))))

const backwardNe=intro(intro(mp(eq(b,1),intro(mp(eq(0,1),ne(0,1,posSucc(0)),via(b,sym(bZero),'hyp'))),mp(eq(n,0),'hyp',nZero))))
lemma('scope_bit14_bit_ne_zero_iff',[n,b],[le(b,1)],['iff',neg(eq(bit(b,n),0)),imp(eq(n,0),eq(b,1))],both(forwardNe,backwardNe))
const congrRem=(n,r)=>residuesCongruent(2,n,r,r,r,'rfl','hyp',smallR(r,smallMod(n,r)))

const addMod=apply('nat_mod_eq_add',[2,n,r,m,q],[congrRem(n,r),congrRem(m,q)])
lemma('scope_bit14_bodd_add',[n,m],[],every([x,r,q,y],impl(R(add(n,m),2,x),R(n,2,r),R(m,2,q),R(add(r,q),2,y),eq(x,y))),gens([x,r,q,y],intros(4,residuesEqual(2,add(n,m),add(r,q),x,y,addMod,'hyp','hyp'))))
const mulMod=apply('nat_mod_eq_mul',[2,n,r,m,q],[congrRem(n,r),congrRem(m,q)])
const prodSmall=convert(mul(r,q),1,mul(r,q),mul(1,1),times(r,1,q,1,smallMod(n,r),smallMod(m,q)))
lemma('scope_bit14_bodd_mul',[n,m],[],every([x,r,q],impl(R(mul(n,m),2,x),R(n,2,r),R(m,2,q),eq(x,mul(r,q)))),gens([x,r,q],intros(3,residuesEqual(2,mul(n,m),mul(r,q),x,mul(r,q),mulMod,'hyp',smallR(mul(r,q),prodSmall)))))
const addOneMod=apply('nat_mod_eq_add_right',[2,n,r,1],[congrRem(n,r)])
const rIsOne=eqLE(r,1,smallMod(n,r),pos(r))
const succModZero=change(t=>M(2,s(n),t),add(r,1),1,rw(r,0,'hyp','ring'),change(t=>M(2,t,add(r,1)),add(n,1),s(n),'ring',addOneMod))
const succModOne=apply('nat_mod_eq_trans',[2,s(n),2,0],[change(t=>M(2,s(n),t),add(r,1),2,rw(r,1,rIsOne,'ring'),change(t=>M(2,t,add(r,1)),add(n,1),s(n),'ring',addOneMod)),use('nat_modulus_mod_eq_zero',2)])
const subT=apply('sub_add_cancel',[1,r,y],[ 'hyp',smallMod(n,r)])

const succ0=via(1,residuesEqual(2,s(n),1,x,1,succModZero,'hyp',smallR(1,refl(1))),sym(via(add(r,y),rw(r,0,'hyp'),subT)))
const succ1=via(0,residuesEqual(2,s(n),0,x,0,succModOne,'hyp',smallR(0,zero(1))),sym(apply('sub_eq_zero',[1,r,y],['hyp',fromEq(1,r,sym(rIsOne))])))
lemma('scope_bit14_bodd_succ',[n],[],every([x,r,y],impl(R(s(n),2,x),R(n,2,r),S(1,r,y),eq(x,y))),gens([x,r,y],intros(3,cases(eq(x,y),eq(r,0),succ0,succ1))))



const pOne=p=>samePower(2,1,p,2,'hyp',onePower(2))
const pZero=p=>zeroPower(2,p,'hyp')
const shiftRightQ=(n,p,q)=>change(t=>Q(n,t,q),p,2,pOne(p),'hyp')
lemma('scope_bit14_shift_right_one',[n],[],every([a,x,y],impl(P(2,1,a),Q(n,a,x),Q(n,2,y),eq(x,y))),gens([a,x,y],intros(3,apply('quotient_unique',[n,2,x,y],[shiftRightQ(n,a,x),'hyp']))))
lemma('scope_bit14_bit_shift_right_one',[b,n],[le(b,1)],every([a,q],impl(P(2,1,a),Q(bit(b,n),a,q),eq(q,n))),gens([a,q],intros(2,have(Q(bit(b,n),2,q),shiftRightQ(bit(b,n),a,q),bitQ(b,n,q)))))

const qPowZero=(n,p,q)=>apply('scope_bit14_div_one',[n,q],[change(t=>Q(n,t,q),p,1,pZero(p),'hyp')])
lemma('scope_bit14_test_bit_zero',[b,n],[le(b,1)],every([a,q,r],impl(P(2,0,a),Q(bit(b,n),a,q),R(q,2,r),eq(r,b))),gens([a,q,r],intros(3,have(R(bit(b,n),2,r),change(t=>R(t,2,r),q,bit(b,n),qPowZero(bit(b,n),a,q),'hyp'),bitR(b,n,r)))))
lemma('scope_bit14_reconstruct_bit',[n],[],every([a,q,c,x,r],impl(P(2,1,a),Q(n,a,q),P(2,0,c),Q(n,c,x),R(x,2,r),eq(bit(r,q),n))),gens([a,q,c,x,r],intros(5,apply('quot_rem_identity',[n,2,q,r],[shiftRightQ(n,a,q),change(t=>R(t,2,r),x,n,qPowZero(n,c,x),'hyp')]))))
lemma('scope_bit14_shift_right_ident',[n,k],[],every([a,x,c,y],impl(P(2,k,a),Q(n,a,x),P(2,k,c),Q(n,c,y),eq(x,y))),gens([a,x,c,y],intros(4,apply('quotient_unique',[n,a,x,y],['hyp',change(t=>Q(n,t,y),c,a,samePower(2,k,c,a,'hyp','hyp'),'hyp')]))))
lemma('scope_bit14_shift_left_ident',[n,k],[],every([a,c],impl(P(2,k,a),P(2,k,c),eq(mul(n,a),mul(n,c)))),gens([a,c],intros(2,congr(t,mul(n,t),a,c,samePower(2,k,a,c,'hyp','hyp')))))
const bitLower=convert(2,bit(b,n),mul(2,1),add(mul(2,n),b),trans(mul(2,1),mul(2,n),bit(b,n),times(2,2,1,n,refl(2),pos(n)),convert(mul(2,n),bit(b,n),add(mul(2,n),0),bit(b,n),plus(mul(2,n),mul(2,n),0,b,refl(mul(2,n)),zero(b)))))
const bitQuot=apply('division_quotient',[bit(b,n),2,n,b],[both(binLt(b),'rfl')])
lemma('scope_bit14_log_bit',[b,n],[le(b,1),neg(eq(n,0))],every([z,w],impl(L(2,bit(b,n),z),L(2,n,w),eq(z,add(w,1)))),gens([z,w],intros(2,apply('log_division_step',[2,bit(b,n),n,z,w],[refl(2),bitLower,bitQuot,'hyp','hyp']))))
const qAllZero=n=>{const [p,q]=vars('zeroPow zeroQuot');return every([p,q],impl(P(2,1,p),Q(n,p,q),eq(q,0)))}
const qNotZero=intro(mp(qAllZero(n),'hyp',gens([c,y],intros(2,via(q,apply('quotient_unique',[n,2,y,q],[shiftRightQ(n,c,y),shiftRightQ(n,a,q)]),'hyp')))))
const nBoundTwo=trans(2,mul(2,q),n,convert(2,mul(2,q),mul(2,1),mul(2,q),times(2,2,1,q,refl(2),pos(q,qNotZero))),apply('quotient_lower',[n,2,q],[shiftRightQ(n,a,q)]))
const log2Step=apply('log_division_step',[2,n,q,z,w],[refl(2),nBoundTwo,shiftRightQ(n,a,q),'hyp','hyp'])
lemma('scope_bit14_log2_shift',[n],[neg(qAllZero(n))],every([z,a,q,w],impl(L(2,n,z),P(2,1,a),Q(n,a,q),L(2,q,w),eq(z,s(w)))),gens([z,a,q,w],intros(4,via(add(w,1),log2Step,'ring'))))
const expStepEq=nextPower(2,n,c,a,'hyp',change(t=>P(2,t,a),add(n,1),s(n),'ring','hyp'))
const bitLow=(b,x)=>convert(mul(2,x),bit(b,x),add(mul(2,x),0),bit(b,x),plus(mul(2,x),mul(2,x),0,b,refl(mul(2,x)),zero(b)))
const bitLtForward=gen(c,intro(readPower(2,add(n,1),a,cancelMulLt(x,c,2,convert(s(mul(x,2)),mul(c,2),s(mul(2,x)),a,leLt(mul(2,x),bit(b,x),a,bitLow(b,x),invoke([t],[P(2,add(n,1),t)],lt(bit(b,x),t),[a])),'ring',expStepEq)))))

const bitLtStep=convert(s(bit(b,x)),mul(2,s(x)),add(mul(2,x),s(b)),add(mul(2,x),2),plus(mul(2,x),mul(2,x),s(b),2,refl(mul(2,x)),binLt(b)))
const bitLtBackward=gen(a,intro(readPower(2,n,c,trans(s(bit(b,x)),mul(2,s(x)),a,bitLtStep,convert(mul(2,s(x)),a,mul(2,s(x)),mul(2,c),times(2,2,s(x),c,refl(2),invoke([u],[P(2,n,u)],lt(x,u),[c])),'ring',via(mul(c,2),'ring',sym(expStepEq)))))))
const bitLtL=(b,x,n)=>{const t=v('limit');return all(t,imp(P(2,add(n,1),t),lt(bit(b,x),t)))}
const bitLtR=(x,n)=>{const t=v('limit');return all(t,imp(P(2,n,t),lt(x,t)))}
lemma('scope_bit14_bit_lt_pow_iff',[b,x,n],[le(b,1)],['iff',bitLtL(b,x,n),bitLtR(x,n)],both(intro(bitLtForward),intro(bitLtBackward)))
const remEq=(b,n,d)=>{const t=v('r');return all(t,imp(R(bit(b,n),2,t),eq(t,d)))}
const subEq=(b,d)=>{const t=v('r');return all(t,imp(S(1,b,t),eq(t,d)))}
const remToB=(b,n,d)=>readR(bit(b,n),2,r,via(r,sym(bitR(b,n,r)),invoke([u],[R(bit(b,n),2,u)],eq(u,d),[r])))
const bToRem=(b,n,d)=>gen(r,intro(via(b,bitR(b,n,r),'hyp')))
const subToB0=readSub(1,b,y,have(eq(y,1),invoke([u],[S(1,b,u)],eq(u,1),[y]),apply('rp_zero_equal',[b],[cancel(b,0,1,convert(add(b,1),add(0,1),add(b,y),1,fromEq(add(b,y),1,apply('sub_add_cancel',[1,b,y],[ 'hyp','hyp'])),congr(t,add(b,t),1,y,sym()),'ring'))])))
const b0ToSub=gen(y,intro(change(t=>eq(y,t),1,1,'rfl',apply('sub_zero',[1,y],[change(t=>S(1,t,y),b,0,'hyp','hyp')]))))
lemma('scope_bit14_bit_mod_one_iff',[b,n],[le(b,1)],['iff',remEq(b,n,1),eq(b,1)],both(intro(remToB(b,n,1)),intro(bToRem(b,n,1))))
lemma('scope_bit14_bit_mod_zero_iff',[b,n],[le(b,1)],['iff',remEq(b,n,0),subEq(b,1)],both(intro(have(eq(b,0),remToB(b,n,0),b0ToSub)),intro(have(eq(b,0),subToB0,bToRem(b,n,0)))))
export const helpers=[...entries].filter(([id])=>id.startsWith('scope_bit14_')).map(([id,r])=>[id,r.formula,r.script])

