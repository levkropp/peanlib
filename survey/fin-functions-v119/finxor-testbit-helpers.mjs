import {helpers as prior} from './finxor-bit-helpers.mjs'
import {entries,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,ex,gens,gen,intro,intros,mp,both,left,right,unpack,obtain,witness,via,sym,rw,lemma,apply,use,have,invoke,spec,cases,absurd,induct,congr} from '../../tools/calculus.mjs'
import {refl,zero,plus,times,weaken,change,convert,ltLe,leLt,posSucc,posPred,succLe,strict,unsucc,notLt,eqLE,ne,conflict,fromEq,notLe,trans,timesLt,plusLt,cancel,prev} from '../../tools/order.mjs'
import {power as P,quotient as Q,remainder as R,log as L} from '../../tools/graphs.mjs'
import {readPower,samePower} from '../../tools/recursion.mjs'
import {readQ} from '../../tools/log-division.mjs'
import {readR} from '../../tools/mod-order.mjs'
import {readLog} from '../../tools/logarithm.mjs'
import {openQ} from '../../tools/division.mjs'
import {pos,reverse,forward} from '../../tools/divisibility.mjs'
import {nonzero} from '../../tools/prime.mjs'
import {powPos} from '../../tools/fact.mjs'
import {onePower,nextPower,sumPower} from '../../tools/power.mjs'
const [n,m,k,b,p,q,r,a,x,y,z,w,c,d,l,t,u,j]=vars('digN digM digK digB digP digQ digR digA digX digY digZ digW digC digD digL digT digU digJ')
const bit=(n,b)=>add(mul(2,n),b)
const posP=(i,p)=>powPos(2,i,p,posSucc(1),'hyp')
const divCompResid=add(mul(p,y),r)
const divCompBound=ltLe(divCompResid,mul(p,s(y)),mul(p,a),convert(s(divCompResid),mul(p,s(y)),add(mul(p,y),s(r)),add(mul(p,y),p),plus(mul(p,y),mul(p,y),s(r),p,refl(mul(p,y)),'hyp')),times(p,p,s(y),a,refl(p),'hyp'))

const compE=via(add(mul(p,add(mul(a,x),y)),r),'ring',add(mul(p,q),r),congr(t,add(mul(p,t),r),add(mul(a,x),y),q),'hyp')
const compD=apply('division_quotient',[n,mul(p,a),x,divCompResid],[both(divCompBound,compE)])
lemma('scope_bit_digit_div_comp',[n,p,a,q,x],[lt(0,p),lt(0,a),Q(n,p,q),Q(q,a,x)],Q(n,mul(p,a),x),openQ(n,p,q,r,openQ(q,a,x,y,compD,'hyp','hyp'),'hyp','hyp'))
const bitBound=convert(s(add(mul(2,r),b)),mul(2,a),add(mul(2,r),s(b)),mul(2,a),trans(add(mul(2,r),s(b)),add(mul(2,r),2),mul(2,a),plus(mul(2,r),mul(2,r),s(b),2,refl(mul(2,r)),succLe(b,1)),convert(add(mul(2,r),2),mul(2,a),mul(2,s(r)),mul(2,a),times(2,2,s(r),a,refl(2),'hyp'))))
const bitEq=via(add(mul(2,add(mul(a,x),r)),b),'ring',congr(t,add(mul(2,t),b),add(mul(a,x),r),n))
const bitQCorrect=apply('division_quotient',[bit(n,b),mul(2,a),x,add(mul(2,r),b)],[both(bitBound,bitEq)])
lemma('scope_bit_digit_bit_quot',[n,b,a,x],[le(b,1),lt(0,a),Q(n,a,x)],Q(bit(n,b),mul(2,a),x),openQ(n,a,x,r,bitQCorrect,'hyp','hyp'))
const shiftP=via(mul(a,2),nextPower(2,k,a,p,'hyp','hyp'),'ring')
const bitQSame=apply('quotient_unique',[bit(n,b),p,q,x],['hyp',change(t=>Q(bit(n,b),t,x),mul(2,a),p,sym(shiftP),apply('scope_bit_digit_bit_quot',[n,b,a,x],['hyp',posP(k,a),'hyp']))])
lemma('scope_bit_digit_bit_succ',[k,b,n],[le(b,1)],every([p,q,r,a,x,y],impl(P(2,s(k),p),Q(bit(n,b),p,q),R(q,2,r),P(2,k,a),Q(n,a,x),R(x,2,y),eq(r,y))),gens([p,q,r,a,x,y],intros(6,apply('remainder_unique',[x,2,r,y],[change(t=>R(t,2,r),q,x,bitQSame,'hyp'),'hyp']))))
export const digitGoal=(n,k,d)=>{const [p,q,r]=vars('digPower digQuot digRem');return every([p,q,r],impl(P(2,k,p),Q(n,p,q),R(q,2,r),eq(r,d)))}
const qzero=apply('quotient_unique',[n,p,q,0],['hyp',apply('division_quotient',[n,p,0,n],[both('hyp','ring')])])
const rzero=apply('remainder_zero',[2,r],[change(t=>R(t,2,r),q,0,qzero,'hyp')])
const pHi=(n,k)=>{const p=v('powBound');return all(p,imp(P(2,k,p),lt(n,p)))}
lemma('scope_bit_digit_false_lt_known',[n,k,p,q,r],[P(2,k,p),lt(n,p),Q(n,p,q),R(q,2,r)],eq(r,0),rzero)
const pHiAt=invoke([u],[P(2,k,u)],lt(n,u),[p])
const digitFalse=gens([p,q,r],intros(3,apply('scope_bit_digit_false_lt_known',[n,k,p,q,r],['hyp',pHiAt,'hyp','hyp'])))
lemma('scope_bit_digit_false_lt',[n,k],[pHi(n,k)],digitGoal(n,k,0),digitFalse)
const lowPow=apply('pow_le_at_log',[2,n,l,l,p],[pos(n),'hyp',refl(l),'hyp'])
const highDouble=change(t=>lt(n,t),mul(p,2),mul(2,p),'ring',apply('lt_pow_at_log',[2,n,l,s(l),mul(p,2)],[refl(2),'hyp',refl(s(l)),apply('power_step',[2,l,p])]))
const lowerQuot=reverse(le(1,q),le(mul(p,1),n),apply('le_quotient_iff',[n,p,q,1],[posP(l,p),'hyp']),convert(mul(p,1),n,p,n,lowPow))
const upperQuot=notLt(1,q,intro(conflict(n,mul(p,2),change(t=>lt(n,t),mul(2,p),mul(p,2),'ring',highDouble),forward(le(2,q),le(mul(p,2),n),apply('le_quotient_iff',[n,p,q,2],[posP(l,p),'hyp'])))))
const qOne=eqLE(q,1,upperQuot,lowerQuot)
const rOne=invoke([u],[R(1,2,u)],eq(u,1),[r],[change(t=>R(t,2,r),q,1,qOne,'hyp')],use('scope_bit14_rem_one'))
lemma('scope_bit_digit_highest_at_log',[n,l],[neg(eq(n,0)),L(2,n,l)],digitGoal(n,l,1),gens([p,q,r],intros(3,rOne)))
const higherFalse=gen(j,intro(apply('scope_bit_digit_false_lt',[n,j],[gen(p,intro(apply('lt_pow_at_log',[2,n,l,j,p],[refl(2),'hyp','hyp','hyp'])))])))
lemma('scope_bit_digit_highest_log',[n,l],[neg(eq(n,0)),L(2,n,l)],and(digitGoal(n,l,1),all(j,imp(lt(l,j),digitGoal(n,j,0)))),both(apply('scope_bit_digit_highest_at_log',[n,l]),higherFalse))
const allZero=n=>{const i=v('digit');return all(i,digitGoal(n,i,0))}
const zeroProof=['dne',intro(readLog(2,n,l,readPower(2,l,p,readQ(n,p,q,readR(q,2,r,mp(eq(0,1),ne(0,1,posSucc(0)),via(r,sym(invoke([a,x,y],[P(2,l,a),Q(n,a,x),R(x,2,y)],eq(y,0),[p,q,r],['hyp','hyp','hyp'],invoke([u],[],digitGoal(n,u,0),[l]))),invoke([a,x,y],[P(2,l,a),Q(n,a,x),R(x,2,y)],eq(y,1),[p,q,r],['hyp','hyp','hyp'],apply('scope_bit_digit_highest_at_log',[n,l])))))))))]
lemma('scope_bit_digit_zero_of_all_zero',[n],[allZero(n)],eq(n,0),zeroProof)




import {strongInduction} from '../../tools/prime-divisors.mjs'
export const digitEqAt=(n,m,k)=>{const [p,q,r,a,x,y]=vars('eqPower eqQuot eqRem eqPower2 eqQuot2 eqRem2');return every([p,q,r,a,x,y],impl(P(2,k,p),Q(n,p,q),R(q,2,r),P(2,k,a),Q(m,a,x),R(x,2,y),eq(r,y)))}
const allEq=(n,m)=>{const k=v('digit');return all(k,digitEqAt(n,m,k))}
const highEq=(n,m,i)=>{const j=v('digit');return all(j,imp(lt(i,j),digitEqAt(n,m,j)))}
const powerProduct=samePower(2,add(k,j),c,mul(p,a),'hyp',sumPower(2,k,j,p,a,'hyp','hyp'))
const qcomp=apply('scope_bit_digit_div_comp',[n,p,a,q,x],[posP(k,p),posP(j,a),'hyp','hyp'])
const shiftQEq=apply('quotient_unique',[n,c,x,d],[change(t=>Q(n,t,x),mul(p,a),c,sym(powerProduct),qcomp),'hyp'])
lemma('scope_bit_digit_quot_shift',[n,k,j],[],every([p,q,a,x,c,d],impl(P(2,k,p),Q(n,p,q),P(2,j,a),Q(q,a,x),P(2,add(k,j),c),Q(n,c,d),eq(x,d))),gens([p,q,a,x,c,d],intros(6,shiftQEq)))
const [P1,Q1,R1,P2,Q2,R2]=vars('Lpow Lquot Lrem Rpow Rquot Rrem')
const atEqual=(n,m,i,p,q,r,a,x,y,d='hyp')=>invoke([P1,Q1,R1,P2,Q2,R2],[P(2,i,P1),Q(n,P1,Q1),R(Q1,2,R1),P(2,i,P2),Q(m,P2,Q2),R(Q2,2,R2)],eq(R1,R2),[p,q,r,a,x,y],Array(6).fill('hyp'),d)
const q0N=apply('quotient_zero',[p,q])
const rem0N=apply('remainder_zero',[2,r],[change(t=>R(t,2,r),q,0,q0N,'hyp')])
const eq0proof=gen(k,gens([a,x,y],intros(3,readPower(2,k,p,readQ(0,p,q,readR(q,2,r,via(r,sym(atEqual(0,m,k,p,q,r,a,x,y,invoke([u],[],digitEqAt(0,m,u),[k]))),rem0N)))))))
const allEqZero=apply('scope_bit_digit_zero_of_all_zero',[m],[eq0proof])
const injProp=n=>{const m=v('other');return all(m,imp(allEq(n,m),eq(n,m)))}

const qSmall=n=>cases(lt(q,n),eq(q,0),change(t=>lt(t,n),0,q,sym(),pos(n)),ltLe(q,mul(2,q),n,convert(s(q),mul(2,q),s(mul(1,q)),mul(2,q),timesLt(1,2,q,q,refl(2),pos(q),refl(q))),apply('quotient_lower',[n,2,q])))

const [pk,qk,rk,ak,xk,yk,ph,lh,rh,uh,vh,wh]=vars('stepP stepQ stepR stepA stepX stepY higherP higherL higherR higherU higherV higherW')
const power1to=n=>use('power_at_one',n)
const shiftTo=(n,m,q,x,k,j,p1,p2)=>{
  const exp=add(k,j)
  const leftEq=invoke([P1,Q1,R1,P2,Q2,R2],[P(2,k,P1),Q(n,P1,Q1),P(2,j,R1),Q(Q1,R1,P2),P(2,exp,Q2),Q(n,Q2,R2)],eq(P2,R2),[p1,q,pk,qk,ph,lh],Array(6).fill('hyp'),use('scope_bit_digit_quot_shift',n,k,j))
  const rightEq=invoke([P1,Q1,R1,P2,Q2,R2],[P(2,k,P1),Q(m,P1,Q1),P(2,j,R1),Q(Q1,R1,P2),P(2,exp,Q2),Q(m,Q2,R2)],eq(P2,R2),[p2,x,ak,xk,uh,vh],Array(6).fill('hyp'),use('scope_bit_digit_quot_shift',m,k,j))
  return {leftEq,rightEq}
}



const shiftedDigits=(n,m,k)=>{const j=v('shiftedIndex');return all(j,digitEqAt(n,m,add(k,j)))}
const shiftPairProof=(n,m,k,j,p,q,x)=>{
 const eqs=shiftTo(n,m,q,x,k,j,p,p)
 const lrem=apply('remainder_unique',[lh,2,rk,rh],[change(t=>R(t,2,rk),qk,lh,eqs.leftEq,'hyp'),'hyp'])
 const rrem=apply('remainder_unique',[vh,2,yk,wh],[change(t=>R(t,2,yk),xk,vh,eqs.rightEq,'hyp'),'hyp'])
 const cmp=atEqual(n,m,add(k,j),ph,lh,rh,uh,vh,wh,invoke([u],[],digitEqAt(n,m,add(k,u)),[j]))
 return via(rh,lrem,wh,cmp,sym(rrem))
}
const shiftEqProof=gen(j,gens([pk,qk,rk,ak,xk,yk],intros(6,readPower(2,add(k,j),ph,readQ(n,ph,lh,readR(lh,2,rh,readPower(2,add(k,j),uh,readQ(m,uh,vh,readR(vh,2,wh,shiftPairProof(n,m,k,j,p,q,x))))))))))
lemma('scope_bit_digit_shift_equal',[n,m,k,p,q,x],[P(2,k,p),Q(n,p,q),Q(m,p,x),shiftedDigits(n,m,k)],allEq(q,x),shiftEqProof)
const injZero=gen(m,intro(sym(allEqZero)))
lemma('scope_bit_digit_inj_zero',[],[],injProp(0),injZero)
const atZeroN=(n)=>apply('division_quotient',[n,1,n,0],[both(posSucc(0),'ring')])
const remEq0=n=>invoke([P1,Q1,R1,P2,Q2,R2],[P(2,0,P1),Q(n,P1,Q1),R(Q1,2,R1),P(2,0,P2),Q(m,P2,Q2),R(Q2,2,R2)],eq(R1,R2),[1,n,r,1,m,y],[use('power_start',2),atZeroN(n),'hyp',use('power_start',2),atZeroN(m),'hyp'],invoke([u],[],digitEqAt(n,m,u),[0]))
const shiftedAll=(n,m)=>gen(j,invoke([u],[],digitEqAt(n,m,u),[add(1,j)]))
const qEqAll=n=>apply('scope_bit_digit_shift_equal',[n,m,1,2,q,x],[onePower(2),'hyp','hyp',shiftedAll(n,m)])
const quotientByIH=(n,ih)=>invoke([u],[allEq(q,u)],eq(q,u),[x],[qEqAll(n)],ih(q,qSmall(n)))
const injEqual=(n,ih)=>via(add(mul(2,q),r),sym(apply('quot_rem_identity',[n,2,q,r])),add(mul(2,x),y),rw(q,x,quotientByIH(n,ih),rw(r,y,remEq0(n))),apply('quot_rem_identity',[m,2,x,y]))

const allZeroFromEq0=(n,m)=>change(t=>allEq(t,m),n,0,'hyp','hyp')
const zeroNBranch=n=>via(0,'hyp',invoke([u],[allEq(0,u)],eq(0,u),[m],[allZeroFromEq0(n,m)],use('scope_bit_digit_inj_zero')))
const injStepFix=(n,ih)=>gen(m,intro(cases(eq(n,m),eq(n,0),zeroNBranch(n),readQ(n,2,q,readQ(m,2,x,readR(n,2,r,readR(m,2,y,injEqual(n,ih))))))))
lemma('scope_bit_digit_inj',[],[],all(n,injProp(n)),strongInduction(injProp,injStepFix))
const lowFalse=invoke([u,t,w],[P(2,k,u),Q(n,u,t),R(t,2,w)],eq(w,0),[p,q,r])
const lowTrue=invoke([u,t,w],[P(2,k,u),Q(m,u,t),R(t,2,w)],eq(w,1),[p,x,y])
const upperShift=(n,m,k)=>gen(j,invoke([u],[lt(k,u)],digitEqAt(n,m,u),[add(s(k),j)],[convert(s(k),add(s(k),j),add(s(k),0),add(s(k),j),plus(s(k),s(k),0,j,refl(s(k)),zero(j)))]))
const topPower=apply('power_step',[2,k,p])
const topEqDigits=apply('scope_bit_digit_shift_equal',[n,m,s(k),mul(p,2),c,d],[topPower,'hyp','hyp',upperShift(n,m,k)])
const topEq=invoke([a],[allEq(c,a)],eq(c,a),[d],[topEqDigits],invoke([a],[],injProp(a),[c],[],use('scope_bit_digit_inj')))
const qDiv2=n=>readQ(q,2,u,change(t=>Q(q,2,t),u,c,apply('quotient_unique',[n,mul(p,2),u,c],[apply('scope_bit_digit_div_comp',[n,p,2,q,u],[posP(k,p),posSucc(1),'hyp','hyp']),'hyp']),'hyp'))
const xDiv2=m=>readQ(x,2,u,change(t=>Q(x,2,t),u,d,apply('quotient_unique',[m,mul(p,2),u,d],[apply('scope_bit_digit_div_comp',[m,p,2,x,u],[posP(k,p),posSucc(1),'hyp','hyp']),'hyp']),'hyp'))
const qEven=via(add(mul(2,c),r),sym(apply('quot_rem_identity',[q,2,c,r],[qDiv2(n),'hyp'])),rw(r,0,lowFalse))
const xOdd=via(add(mul(2,d),y),sym(apply('quot_rem_identity',[x,2,d,y],[xDiv2(m),'hyp'])),rw(y,1,lowTrue))
const qLtX=change(t=>lt(q,t),add(mul(2,d),1),x,sym(xOdd),change(t=>lt(t,add(mul(2,d),1)),mul(2,d),q,sym(via(mul(2,c),qEven,congr(t,mul(2,t),c,d,topEq))),convert(s(mul(2,d)),add(mul(2,d),1),s(mul(2,d)),s(mul(2,d)),refl(s(mul(2,d))))))
const nLtM=ltLe(n,mul(p,s(q)),m,apply('quotient_upper',[n,p,q],[posP(k,p),'hyp']),trans(mul(p,s(q)),mul(p,x),m,times(p,p,s(q),x,refl(p),qLtX),apply('quotient_lower',[m,p,x])))
const lexProof=readPower(2,k,p,readQ(n,p,q,readR(q,2,r,readQ(m,p,x,readR(x,2,y,readQ(n,mul(p,2),c,readQ(m,mul(p,2),d,nLtM)))))))
lemma('scope_bit_digit_lex_lt',[n,m,k],[digitGoal(n,k,0),digitGoal(m,k,1),highEq(n,m,k)],lt(n,m),lexProof)
const logEq=all(t,imp(L(2,n,t),eq(t,l)))
const actualL=readLog(2,n,t,change(a=>L(2,n,a),t,l,invoke([u],[L(2,n,u)],eq(u,l),[t]),'hyp'))
lemma('scope_bit_digit_actual_highest',[n,l],[neg(eq(n,0)),logEq],and(digitGoal(n,l,1),all(j,imp(lt(l,j),digitGoal(n,j,0)))),apply('scope_bit_digit_highest_log',[n,l],['hyp',actualL]))
export const helpers=[...prior,...[...entries].filter(([id,r])=>id.startsWith('scope_bit_digit_')).map(([id,r])=>[id,r.formula,r.script])]


