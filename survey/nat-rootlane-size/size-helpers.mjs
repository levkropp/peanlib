import {helpers as prior} from './bit-helpers.mjs'
import {entries,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,all,every,ex,gens,gen,intro,intros,mp,both,left,right,unpack,obtain,witness,via,sym,rw,lemma,apply,use,have,invoke,spec,cases,absurd,induct,congr} from '../../tools/calculus.mjs'
import {refl,zero,plus,times,weaken,change,convert,ltLe,leLt,posSucc,posPred,succLe,strict,unsucc,notLt,eqLE,ne,conflict,fromEq,notLe,trans,timesLt,cancel,prev,posMul,cancelMulLt} from '../../tools/order.mjs'
import {power as P,log as L,sub as S} from '../../tools/graphs.mjs'
import {readPower,samePower} from '../../tools/recursion.mjs'
import {readSub} from '../../tools/log-division.mjs'
import {readLog} from '../../tools/logarithm.mjs'
import {powPos} from '../../tools/fact.mjs'
import {zeroPower,nextPower} from '../../tools/power.mjs'
import {pos} from '../../tools/divisibility.mjs'
import {nonzero} from '../../tools/prime.mjs'
const [n,m,k,p,z,w,l,q,a,b,c,x,t,u]=vars('sizeN sizeM sizeK sizePow sizeZ sizeW sizeLog sizeQ sizeA sizeB sizeC sizeX sizeT sizeU')
export const SZ=(n,z)=>{const l=v('sizeLog');return and(imp(eq(n,0),eq(z,0)),imp(neg(eq(n,0)),all(l,imp(L(2,n,l),eq(z,s(l))))))}
const sizeTail=(n,z)=>{const l=v('sizeLog');return all(l,imp(L(2,n,l),eq(z,s(l))))}
const sz0=(n,z)=>mp(eq(n,0),left(imp(neg(eq(n,0)),sizeTail(n,z))))
const szLog=(n,z,l,nn='hyp')=>invoke([u],[L(2,n,u)],eq(z,s(u)),[l],['hyp'],mp(neg(eq(n,0)),right(imp(eq(n,0),eq(z,0))),nn))
lemma('scope_bit_size_total',[n],[],ex(z,SZ(n,z)),cases(ex(z,SZ(n,z)),eq(n,0),witness(0,both(intro('rfl'),intro(absurd(mp(eq(n,0),'hyp','hyp'))))),readLog(2,n,l,witness(s(l),both(intro(absurd(mp(eq(n,0),'hyp','hyp'))),intro(gen(q,intro(congr(t,s(t),l,q,apply('log_unique',[2,n,l,q]))))))))))
const readSize=(n,z,body)=>obtain(z,SZ(n,z),use('scope_bit_size_total',n),body)
const sLe=(n,m)=>{const z=v('sz');return all(z,imp(SZ(n,z),le(z,m)))}
const pLt=(n,m)=>{const p=v('pw');return all(p,imp(P(2,m,p),lt(n,p)))}
const lLe=(n,m)=>{const z=v('sz');return all(z,imp(SZ(n,z),lt(m,z)))}
const pLe=(n,m)=>{const p=v('pw');return all(p,imp(P(2,m,p),le(p,n)))}
const posP=(m,p)=>powPos(2,m,p,posSucc(1),'hyp')
const smallN=n=>change(x=>lt(x,p),0,n,sym(),posP(m,p))
const wLtM=change(t=>le(t,m),z,s(w),szLog(n,z,w),invoke([u],[SZ(n,u)],le(u,m),[z]))
const posLt=readLog(2,n,w,readSize(n,z,apply('lt_pow_at_log',[2,n,w,m,p],[refl(2),'hyp',wLtM,'hyp'])))
const forwardLe=gen(p,intro(cases(lt(n,p),eq(n,0),smallN(n),posLt)))
const backwardLe=gen(z,intro(cases(le(z,m),eq(n,0),change(t=>le(t,m),0,z,sym(sz0(n,z)),zero(m)),readLog(2,n,w,readPower(2,m,p,change(t=>le(t,m),s(w),z,sym(szLog(n,z,w)),apply('log_lt_at_pow',[2,n,w,m,p],[pos(n),'hyp','hyp',invoke([u],[P(2,m,u)],lt(n,u),[p])])))))))
lemma('scope_bit_size_le_iff',[n,m],[],['iff',sLe(n,m),pLt(n,m)],both(intro(forwardLe),intro(backwardLe)))
const forwardLtZero=readSize(n,z,absurd(conflict(m,0,change(t=>lt(m,t),z,0,sz0(n,z),invoke([u],[SZ(n,u)],lt(m,u),[z])),zero(m))))
const mLeW=unsucc(m,w,change(t=>lt(m,t),z,s(w),szLog(n,z,w),invoke([u],[SZ(n,u)],lt(m,u),[z])))
const forwardLt=gen(p,intro(cases(le(p,n),eq(n,0),forwardLtZero,readLog(2,n,w,readSize(n,z,apply('pow_le_at_log',[2,n,w,m,p],[pos(n),'hyp',mLeW,'hyp']))))))
const backwardLtZero=readPower(2,m,p,absurd(conflict(0,p,posP(m,p),change(t=>le(p,t),n,0,'hyp',invoke([u],[P(2,m,u)],le(u,n),[p])))))
const backwardLt=gen(z,intro(cases(lt(m,z),eq(n,0),backwardLtZero,readPower(2,m,p,readLog(2,n,w,change(t=>lt(m,t),s(w),z,sym(szLog(n,z,w)),succLe(m,w,apply('le_log_at_pow',[2,n,w,m,p],[refl(2),'hyp','hyp',invoke([u],[P(2,m,u)],le(u,n),[p])]))))))))
lemma('scope_bit_size_lt_iff',[m,n],[],['iff',lLe(n,m),pLe(n,m)],both(intro(forwardLt),intro(backwardLt)))
const szPos=n=>{const z=v('sz');return all(z,imp(SZ(n,z),lt(0,z)))}
const szEq0=n=>{const z=v('sz');return all(z,imp(SZ(n,z),eq(z,0)))}
lemma('scope_bit_size_pos_iff',[n],[],['iff',szPos(n),lt(0,n)],both(intro(pos(n,intro(readSize(n,z,conflict(0,0,change(t=>lt(0,t),z,0,sz0(n,z),invoke([u],[SZ(n,u)],lt(0,u),[z])),zero(0)))))),intro(gen(z,intro(readLog(2,n,w,change(t=>lt(0,t),s(w),z,sym(szLog(n,z,w,nonzero(n,'hyp'))),posSucc(w))))))))
lemma('scope_bit_size_zero_iff',[n],[],['iff',szEq0(n),eq(n,0)],both(intro(['dne',intro(readLog(2,n,w,readSize(n,z,mp(eq(0,s(w)),ne(0,s(w),posSucc(w)),sym(via(z,sym(szLog(n,z,w)),invoke([u],[SZ(n,u)],eq(u,0),[z])))))))]),intro(gen(z,intro(sz0(n,z))))))
const sizeSelfZero=change(t=>lt(t,p),0,n,sym(),change(t=>lt(0,t),1,p,sym(zeroPower(2,p,change(t=>P(2,t,p),z,0,sz0(n,z),'hyp'))),posSucc(0)))
const sizeSelfPos=readLog(2,n,w,apply('lt_pow_at_log',[2,n,w,z,p],[refl(2),'hyp',change(t=>lt(w,t),s(w),z,sym(szLog(n,z,w)),refl(s(w))),'hyp']))
lemma('scope_bit_size_lt_self',[n],[],every([z,p],impl(SZ(n,z),P(2,z,p),lt(n,p))),gens([z,p],intros(2,cases(lt(n,p),eq(n,0),sizeSelfZero,sizeSelfPos))))
const pow2pos=powPos(2,n,p,posSucc(1),'hyp')
const logEqN=invoke([a,b],[P(2,n,a),L(2,a,b)],eq(b,n),[p,w],['hyp','hyp'],invoke([k],[],every([a,b],impl(P(2,k,a),L(2,a,b),eq(b,k))),[n],[],apply('nat_log_pow',[2],[refl(2)])))
const sizePowRes=readLog(2,p,w,via(s(w),szLog(p,z,w,nonzero(p,pow2pos)),s(n),congr(t,s(t),w,n,logEqN),'ring'))
lemma('scope_bit_size_pow',[n],[],every([p,z],impl(P(2,n,p),SZ(p,z),eq(z,add(n,1)))),gens([p,z],intros(2,sizePowRes)))
const nNonzero=nonzero(n,ltLe(0,m,n,pos(m),'hyp'))
const mono0=change(t=>le(t,z),0,w,sym(sz0(m,w)),zero(z))
const monoPos=readLog(2,m,l,readLog(2,n,k,convert(w,z,s(l),s(k),succLe(l,k,apply('log_increasing',[2,m,n,l,k])),szLog(m,w,l),sym(szLog(n,z,k,nNonzero)))))
lemma('scope_bit_size_mono',[m,n],[le(m,n)],every([w,z],impl(SZ(m,w),SZ(n,z),le(w,z))),gens([w,z],intros(2,cases(le(w,z),eq(m,0),mono0,monoPos))))
const bit=(b,n)=>add(mul(2,n),b)
const bit0=n=>via(b,rw(n,0,'hyp'),rw(b,1,eqLE(b,1,'hyp',pos(b,intro(mp(eq(bit(b,n),0),'hyp',rw(n,0,'hyp',rw(b,0,'hyp'))))))))
const bitOneLog=have(eq(bit(b,n),1),bit0(n),readLog(2,bit(b,n),l,via(s(l),szLog(bit(b,n),z,l,'hyp'),1,congr(t,s(t),l,0,apply('log_unique',[2,bit(b,n),l,0],['hyp',change(t=>L(2,t,0),1,bit(b,n),sym(),apply('log_below_base',[2,1],[refl(2)]))])),rw(w,0,sz0(n,w)))))
const bitPosSize=readLog(2,bit(b,n),l,readLog(2,n,k,via(s(l),szLog(bit(b,n),z,l,'hyp'),s(add(k,1)),congr(t,s(t),l,add(k,1),invoke([a,c],[L(2,bit(b,n),a),L(2,n,c)],eq(a,add(c,1)),[l,k],['hyp','hyp'],apply('scope_bit14_log_bit',[b,n]))),rw(w,s(k),szLog(n,w,k)))))
lemma('scope_bit_size_bit',[b,n],[le(b,1),neg(eq(bit(b,n),0))],every([z,w],impl(SZ(bit(b,n),z),SZ(n,w),eq(z,s(w)))),gens([z,w],intros(2,cases(eq(z,s(w)),eq(n,0),bitOneLog,bitPosSize))))



lemma('scope_bit_size_one',[],[],all(z,imp(SZ(1,z),eq(z,1))),gen(z,intro(readLog(2,1,w,via(s(w),szLog(1,z,w,nonzero(1,posSucc(0))),congr(t,s(t),w,0,apply('log_unique',[2,1,w,0],['hyp',apply('log_below_base',[2,1],[refl(2)])])))))))
const logMulProp=k=>{const [p,z]=vars('logMulPow logMulZ');return every([p,z],impl(P(2,k,p),L(2,n,z),L(2,mul(n,p),add(z,k))))}
const logMulBase=gens([p,z],intros(2,change(t=>L(2,t,add(z,0)),n,mul(n,p),rw(p,1,zeroPower(2,p,'hyp')),change(t=>L(2,n,t),z,add(z,0),'ring','hyp'))))
const oldMulLog=invoke([t,u],[P(2,k,t),L(2,n,u)],L(2,mul(n,t),add(u,k)),[q,z])
const pqEq=nextPower(2,k,q,p,'hyp','hyp')
const logMulPos=posMul(n,q,pos(n),powPos(2,k,q,posSucc(1),'hyp'))
const mulStepL=apply('log_mul_step',[2,mul(n,q),add(z,k)],[refl(2),logMulPos,oldMulLog])
const logMulStep=gens([p,z],intros(2,readPower(2,k,q,change(t=>L(2,t,add(z,s(k))),mul(mul(n,q),2),mul(n,p),via(mul(n,mul(q,2)),'ring',congr(t,mul(n,t),mul(q,2),p,sym(pqEq))),change(t=>L(2,mul(mul(n,q),2),t),s(add(z,k)),add(z,s(k)),'ring',mulStepL)))))
lemma('scope_bit_size_log_mul_pow',[n],[neg(eq(n,0))],all(k,logMulProp(k)),induct(k,logMulBase,logMulStep))
const sizeLeftProof=readLog(2,n,l,readLog(2,mul(n,p),k,via(s(k),szLog(mul(n,p),z,k,nonzero(mul(n,p),posMul(n,p,pos(n),powPos(2,m,p,posSucc(1),'hyp')))),s(add(l,m)),congr(t,s(t),k,add(l,m),apply('log_unique',[2,mul(n,p),k,add(l,m)],['hyp',invoke([t,u],[P(2,m,t),L(2,n,u)],L(2,mul(n,t),add(u,m)),[p,l],['hyp','hyp'],invoke([a],[],logMulProp(a),[m],[],apply('scope_bit_size_log_mul_pow',[n])))])),rw(w,s(l),szLog(n,w,l)))))
lemma('scope_bit_size_shift_left',[n],[neg(eq(n,0))],all(m,every([p,z,w],impl(P(2,m,p),SZ(mul(n,p),z),SZ(n,w),eq(z,add(w,m))))),gen(m,gens([p,z,w],intros(3,sizeLeftProof))))



lemma('scope_bit_size_shift_left_ordered',[n,m],[neg(eq(n,0))],every([p,z,w],impl(P(2,m,p),SZ(mul(n,p),z),SZ(n,w),eq(z,add(w,m)))),invoke([a],[],every([p,z,w],impl(P(2,a,p),SZ(mul(n,p),z),SZ(n,w),eq(z,add(w,a)))),[m],[],apply('scope_bit_size_shift_left',[n])))



lemma('scope_bit_size_unique',[n,z,w],[SZ(n,z),SZ(n,w)],eq(z,w),cases(eq(z,w),eq(n,0),via(0,sz0(n,z),sym(sz0(n,w))),readLog(2,n,l,via(s(l),szLog(n,z,l),sym(szLog(n,w,l))))))
const A=(b,m,p)=>mul(add(m,b),p)
const fillPos=(k,p)=>powPos(2,k,p,posSucc(1),'hyp')
const fillLow=(b,m,k,p)=>trans(b,add(m,b),A(b,m,p),convert(b,add(m,b),add(0,b),add(m,b),plus(0,m,b,b,zero(m),refl(b))),convert(add(m,b),A(b,m,p),mul(add(m,b),1),A(b,m,p),times(add(m,b),add(m,b),1,p,refl(add(m,b)),fillPos(k,p))))
const fEq=(b,m,k,p,x)=>apply('sub_add_cancel',[A(b,m,p),b,x],['hyp',fillLow(b,m,k,p)])
const sizeFillProp=k=>{const [p,x,z,w]=vars('sizeFillPower sizeFillX sizeFillZ sizeFillW');return every([p,x,z,w],impl(P(2,k,p),S(A(b,m,p),b,x),neg(eq(x,0)),SZ(x,z),SZ(m,w),eq(z,add(w,k))))}
const fBaseX=apply('add_sub_cancel',[m,b,x],[change(t=>S(t,b,x),A(b,m,p),add(m,b),rw(p,1,zeroPower(2,p,'hyp')),'hyp')])
const fillBase=gens([p,x,z,w],intros(5,via(w,apply('scope_bit_size_unique',[m,z,w],[change(t=>SZ(t,z),x,m,fBaseX,'hyp'),'hyp']),'ring')))
const [p0,x0,z0]=vars('oldPower oldFill oldSize')
const pSucc=k=>nextPower(2,k,p0,p,'hyp','hyp')
const fillSum=k=>via(A(b,m,p),fEq(b,m,s(k),p,x),mul(add(m,b),mul(p0,2)),congr(t,mul(add(m,b),t),p,mul(p0,2),pSucc(k)),mul(A(b,m,p0),2),'ring',mul(add(b,x0),2),congr(t,mul(t,2),A(b,m,p0),add(b,x0),sym(fEq(b,m,k,p0,x0))),'ring')
const fillStepEq=k=>eqLE(x,bit(b,x0),cancel(x,bit(b,x0),b,fromEq(add(x,b),add(bit(b,x0),b),via(add(b,x),'ring',add(b,bit(b,x0)),fillSum(k),'ring'))),cancel(bit(b,x0),x,b,fromEq(add(bit(b,x0),b),add(x,b),via(add(b,bit(b,x0)),'ring',add(b,x),sym(fillSum(k)),'ring'))))
const fillPrevBit=k=>change(t=>SZ(t,z),x,bit(b,x0),fillStepEq(k),'hyp')
const fillBitNZ=k=>intro(mp(eq(x,0),'hyp',via(bit(b,x0),fillStepEq(k),'hyp')))
const zBit=k=>invoke([u,t],[SZ(bit(b,x0),u),SZ(x0,t)],eq(u,s(t)),[z,z0],[fillPrevBit(k),'hyp'],apply('scope_bit_size_bit',[b,x0],['hyp',fillBitNZ(k)]))
const ihSize=k=>invoke([a,c,u,t],[P(2,k,a),S(A(b,m,a),b,c),neg(eq(c,0)),SZ(c,u),SZ(m,t)],eq(u,add(t,k)),[p0,x0,z0,w])
const goodStep=k=>via(s(z0),zBit(k),s(add(w,k)),congr(t,s(t),z0,add(w,k),ihSize(k)),'ring') // corrected below
const bNZ=k=>intro(mp(eq(x,0),'hyp',via(bit(b,x0),fillStepEq(k),rw(x0,0,'hyp',rw(b,0,'hyp')))))
const bOne=k=>eqLE(b,1,'hyp',pos(b,bNZ(k)))
const AP1=k=>via(add(b,x0),sym(fEq(b,m,k,p0,x0)),rw(x0,0,'hyp',rw(b,1,bOne(k))))
const mBound=k=>trans(add(m,b),A(b,m,p0),1,convert(add(m,b),A(b,m,p0),mul(add(m,b),1),A(b,m,p0),times(add(m,b),add(m,b),1,p0,refl(add(m,b)),fillPos(k,p0))),fromEq(A(b,m,p0),1,AP1(k)))
const mZero=k=>apply('rp_zero_equal',[m],[unsucc(m,0,convert(s(m),1,add(m,b),1,mBound(k),rw(b,1,bOne(k)),'ring'))])
const pBound=k=>trans(p0,A(b,m,p0),1,convert(p0,A(b,m,p0),mul(1,p0),A(b,m,p0),times(1,add(m,b),p0,p0,change(t=>le(1,t),b,add(m,b),rw(m,0,mZero(k)),fromEq(1,b,sym(bOne(k)))),refl(p0))),fromEq(A(b,m,p0),1,AP1(k)))
const kZero=k=>['dne',intro(conflict(1,p0,apply('power_mono_exponent',[2,1,k,2,p0],[posSucc(1),pos(k),use('power_at_one',2),'hyp']),pBound(k)))]
const xOne=k=>via(bit(b,x0),fillStepEq(k),rw(x0,0,'hyp',rw(b,1,bOne(k))))
const badStep=k=>via(1,invoke([u],[SZ(1,u)],eq(u,1),[z],[change(t=>SZ(t,z),x,1,xOne(k),'hyp')],use('scope_bit_size_one')),rw(w,0,sz0(m,w),rw(k,0,kZero(k))))
const fillStep=k=>gens([p,x,z,w],intros(5,readPower(2,k,p0,readSub(A(b,m,p0),b,x0,readSize(x0,z0,cases(eq(z,add(w,s(k))),eq(x0,0),have(eq(m,0),mZero(k),badStep(k)),goodStep(k)))))))
lemma('scope_bit_size_shift_fill_core',[b,m],[le(b,1)],all(k,sizeFillProp(k)),induct(k,fillBase,fillStep(k)))
const fillGraphZero=(b,m,n)=>{const [p,z]=vars('fillPower fillValue');return every([p,z],impl(P(2,n,p),S(A(b,m,p),b,z),eq(z,0)))}
const actualFillNZ=intro(mp(fillGraphZero(b,m,n),'hyp',gens([p0,x0],intros(2,via(x,apply('sub_unique',[A(b,m,p),b,x0,x],[change(t=>S(t,b,x0),A(b,m,p0),A(b,m,p),congr(t,mul(add(m,b),t),p0,p,samePower(2,n,p0,p,'hyp','hyp')),'hyp'),'hyp']),'hyp')))))
const fillSizeAt=invoke([u,t,a,c],[P(2,n,u),S(A(b,m,u),b,t),neg(eq(t,0)),SZ(t,a),SZ(m,c)],eq(a,add(c,n)),[p,x,z,w],['hyp','hyp',actualFillNZ,'hyp','hyp'],invoke([u],[],sizeFillProp(u),[n],[],apply('scope_bit_size_shift_fill_core',[b,m])))
lemma('scope_bit_size_shift_fill',[b,m,n],[le(b,1),neg(fillGraphZero(b,m,n))],every([p,x,z,w],impl(P(2,n,p),S(A(b,m,p),b,x),SZ(x,z),SZ(m,w),eq(z,add(w,n)))),gens([p,x,z,w],intros(4,fillSizeAt)))
export const helpers=[...prior,...[...entries].filter(([id,r])=>id.startsWith('scope_bit_size_')).map(([id,r])=>[id,r.formula,r.script])]


