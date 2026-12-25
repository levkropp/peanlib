import {pos} from '../../tools/divisibility.mjs'
import {helpers as prior,digitGoal,digitEqAt} from '../nat-bit14/testbit-helpers.mjs'
import {entries,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,ex,gens,gen,intro,intros,mp,both,left,right,unpack,obtain,witness,via,sym,rw,lemma,apply,use,have,invoke,spec,cases,absurd,induct,congr} from '../../tools/calculus.mjs'
import {refl,zero,plus,times,weaken,change,convert,ltLe,leLt,posSucc,posPred,succLe,strict,unsucc,notLt,eqLE,ne,conflict,fromEq,notLe,trans,timesLt,plusLt,cancel,prev} from '../../tools/order.mjs'
import {onePower,nextPower,zeroPower} from "../../tools/power.mjs"
import {powPos} from "../../tools/fact.mjs"
import {power as P,quotient as Q,remainder as R} from '../../tools/graphs.mjs'
import {readPower,samePower} from '../../tools/recursion.mjs'
import {readQ} from '../../tools/log-division.mjs'
import {readR,remBound} from '../../tools/mod-order.mjs'
const [f0,f1,f2,f3,n,m,z,k,p,q,r,a,x,y,b,u,vv,t,j,h,w,c,d]=vars('bf00 bf01 bf10 bf11 bn bm bz bk bp bq br ba bx by bb bu bvv bt bj bh bw bc bd')
const table=[f0,f1,f2,f3]
const ds=(F,a,b,r,s,t)=>[imp(eq(a,0),eq(t,mul(F[1],s))),imp(eq(b,0),eq(t,mul(F[2],r))),...[[0,0],[0,1],[1,0],[1,1]].map(([i,j])=>impl(neg(eq(a,0)),neg(eq(b,0)),eq(r,i),eq(s,j),eq(t,F[i*2+j])))]
export const D=(F,a,b,r,s,t)=>conj(...ds(F,a,b,r,s,t))
export const B=(F,n,m,z)=>{const [k,p,a,b,q,r,s,t]=vars('bwK bwP bwA bwB bwQ bwR bwS bwT');return every([k,p,a,b,q,r,s,t],impl(P(2,k,p),Q(n,p,a),Q(m,p,b),Q(z,p,q),R(a,2,r),R(b,2,s),R(q,2,t),D(F,a,b,r,s,t)))}
const at=(F,n,m,z,k,p,a,b,q,r,s,t,proof='hyp',pfs=[])=>{const [K,Pv,A,Bv,Qv,Rv,Sv,Tv]=vars('atK atP atA atB atQ atR atS atT');return invoke([K,Pv,A,Bv,Qv,Rv,Sv,Tv],[P(2,K,Pv),Q(n,Pv,A),Q(m,Pv,Bv),Q(z,Pv,Qv),R(A,2,Rv),R(Bv,2,Sv),R(Qv,2,Tv)],D(F,A,Bv,Rv,Sv,Tv),[k,p,a,b,q,r,s,t],Array.from({length:7},(_,i)=>pfs[i]??'hyp'),proof)}
const leftRule=(F,a,b,r,s,t,pf)=>mp(eq(a,0),left(conj(...ds(F,a,b,r,s,t).slice(1)),pf))
const rightRule=(F,a,b,r,s,t,pf)=>mp(eq(b,0),left(conj(...ds(F,a,b,r,s,t).slice(2)),right(ds(F,a,b,r,s,t)[0],pf)))
const zeroDigit=q=>apply('remainder_zero',[2,q])
const zeroQuot=(p,q)=>apply('quotient_zero',[p,q])
const inputLeft0=(F,m,z,k,p,a,b,q,r,s,t)=>mp(eq(a,0),left(conj(...ds(F,a,b,r,s,t).slice(1)),at(F,0,m,z,k,p,a,b,q,r,s,t)),zeroQuot(p,a))
const inputRight0=(F,n,z,k,p,a,b,q,r,s,t)=>mp(eq(b,0),left(conj(...ds(F,a,b,r,s,t).slice(2)),right(ds(F,a,b,r,s,t)[0],at(F,n,0,z,k,p,a,b,q,r,s,t))),zeroQuot(p,b))
const leftZeroProof=gen(k,gens([p,q,t],intros(3,readQ(0,p,a,readQ(m,p,b,readR(a,2,r,readR(b,2,y,via(mul(f1,y),inputLeft0(table,m,z,k,p,a,b,q,r,y,t),rw(f1,0,'hyp')))))))))
const rightZeroProof=gen(k,gens([p,q,t],intros(3,readQ(n,p,a,readQ(0,p,b,readR(a,2,r,readR(b,2,y,via(mul(f2,r),inputRight0(table,n,z,k,p,a,b,q,r,y,t),rw(f2,0,'hyp')))))))))
lemma('scope_bw_left_zero_false',[...table,m,z],[B(table,0,m,z),eq(f1,0)],eq(z,0),apply('scope_bit_digit_zero_of_all_zero',[z],[leftZeroProof]))
lemma('scope_bw_right_zero_false',[...table,n,z],[B(table,n,0,z),eq(f2,0)],eq(z,0),apply('scope_bit_digit_zero_of_all_zero',[z],[rightZeroProof]))
const allDigitsEq=(a,b)=>{const k=v('cmpK');return all(k,digitEqAt(a,b,k))}
const injProp=n=>{const m=v('cmpM');return all(m,imp(allDigitsEq(n,m),eq(n,m)))}
const inj=(a,b,p)=>invoke([u],[allDigitsEq(a,u)],eq(a,u),[b],[p],invoke([u],[],injProp(u),[a],[],use('scope_bit_digit_inj')))
const alignQ=(n,k,p,u,x)=>change(t=>Q(n,t,x),u,p,samePower(2,k,u,p,'hyp','hyp'),'hyp')
const leftOneProof=gen(k,gens([p,q,t,u,x,y],intros(6,readQ(0,p,a,readR(a,2,r,via(mul(f1,y),mp(eq(a,0),left(conj(...ds(table,a,x,r,y,t).slice(1)),at(table,0,m,z,k,p,a,x,q,r,y,t,'hyp',['hyp','hyp',alignQ(m,k,p,u,x)])),zeroQuot(p,a)),rw(f1,1,'hyp')))))))
const rightOneProof=gen(k,gens([p,q,t,u,x,y],intros(6,readQ(0,p,b,readR(b,2,r,via(mul(f2,y),mp(eq(b,0),left(conj(...ds(table,x,b,y,r,t).slice(2)),right(ds(table,x,b,y,r,t)[0],at(table,n,0,z,k,p,x,b,q,y,r,t,'hyp',['hyp',alignQ(n,k,p,u,x)]))),zeroQuot(p,b)),rw(f2,1,'hyp')))))))
lemma('scope_bw_left_zero_true',[...table,m,z],[B(table,0,m,z),eq(f1,1)],eq(z,m),inj(z,m,leftOneProof))
lemma('scope_bw_right_zero_true',[...table,n,z],[B(table,n,0,z),eq(f2,1)],eq(z,n),inj(z,n,rightOneProof))
const mZeroProof=gen(k,gens([p,q,t],intros(3,readQ(0,p,a,readQ(0,p,b,readR(a,2,r,readR(b,2,y,via(mul(f1,y),inputLeft0(table,0,z,k,p,a,b,q,r,y,t),rw(y,0,apply('remainder_zero',[2,y],[change(t=>R(t,2,y),b,0,zeroQuot(p,b),'hyp')]))))))))))
lemma('scope_bw_both_zero',[...table,z],[B(table,0,0,z)],eq(z,0),apply('scope_bit_digit_zero_of_all_zero',[z],[mZeroProof]))
lemma('scope_bw_zero_left_exact',[...table,m,z],[B(table,0,m,z)],and(imp(eq(f1,0),eq(z,0)),imp(eq(f1,1),eq(z,m))),both(intro(apply('scope_bw_left_zero_false',[...table,m,z])),intro(apply('scope_bw_left_zero_true',[...table,m,z]))))
lemma('scope_bw_zero_right_exact',[...table,n,z],[B(table,n,0,z)],and(imp(eq(f2,0),eq(z,0)),imp(eq(f2,1),eq(z,n))),both(intro(apply('scope_bw_right_zero_false',[...table,n,z])),intro(apply('scope_bw_right_zero_true',[...table,n,z]))))
const projection=(i,fs,d='hyp')=>i===0?(fs.length===1?d:left(conj(...fs.slice(1)),d)):projection(i-1,fs.slice(1),right(fs[0],d))
const digitPairs=[[0,0],[0,1],[1,0],[1,1]]
export const truth=(F,r,y,t)=>conj(...digitPairs.map(([i,j])=>impl(eq(r,i),eq(y,j),eq(t,F[i*2+j]))))
const rzeroIf=(a,r)=>apply('remainder_zero',[2,r],[change(t=>R(t,2,r),a,0,'hyp','hyp')])
const conflictOne=(a,r)=>absurd(mp(eq(0,1),ne(0,1,posSucc(0)),via(r,sym(rzeroIf(a,r)),'hyp')))
const branch=(i,j)=>{
 const target=eq(t,table[i*2+j]),fields=ds(table,a,b,r,y,t)
 const leftP=i===1?conflictOne(a,r):via(mul(f1,y),mp(eq(a,0),projection(0,fields)),rw(y,j,'hyp',j===0?rw(f0,0,'hyp'):'ring'))
 const rightP=j===1?conflictOne(b,y):via(mul(f2,r),mp(eq(b,0),projection(1,fields)),rw(r,i,'hyp',i===0?rw(f0,0,'hyp'):'ring'))
 const interior=mp(eq(y,j),mp(eq(r,i),mp(neg(eq(b,0)),mp(neg(eq(a,0)),projection(2+i*2+j,fields)))))
 return intros(2,cases(target,eq(a,0),leftP,cases(target,eq(b,0),rightP,interior)))
}
lemma('scope_bw_truth_read',[...table,a,b,r,y,t],[eq(f0,0),R(a,2,r),R(b,2,y),D(table,a,b,r,y,t)],truth(table,r,y,t),both(branch(0,0),both(branch(0,1),both(branch(1,0),branch(1,1)))))
const atTruth=(F,n,m,z,k,p,a,b,q,r,s,t,proof='hyp',zero='hyp',pfs=[])=>apply('scope_bw_truth_read',[...F,a,b,r,s,t],[zero,pfs[4]??'hyp',pfs[5]??'hyp',at(F,n,m,z,k,p,a,b,q,r,s,t,proof,pfs)])
const truthGraph=(F,n,m,z)=>{const [k,p,a,b,q,r,s,t]=vars('tgK tgP tgA tgB tgQ tgR tgS tgT');return every([k,p,a,b,q,r,s,t],impl(P(2,k,p),Q(n,p,a),Q(m,p,b),Q(z,p,q),R(a,2,r),R(b,2,s),R(q,2,t),truth(F,r,s,t)))}
lemma('scope_bw_truth_graph',[...table,n,m,z],[eq(f0,0),B(table,n,m,z)],truthGraph(table,n,m,z),gens([k,p,a,b,q,r,y,t],intros(7,atTruth(table,n,m,z,k,p,a,b,q,r,y,t))))
const commFields1=ds(table,a,b,r,y,t),commFields2=ds(table,b,a,y,r,c)
const d1=i=>projection(i,commFields1),d2=i=>projection(i,commFields2)
const cLeft=via(mul(f1,y),mp(eq(a,0),d1(0)),mul(f2,y),rw(f1,f2,'hyp'),sym(mp(eq(a,0),d2(1))))
const cRight=via(mul(f2,r),mp(eq(b,0),d1(1)),mul(f1,r),rw(f2,f1,sym()),sym(mp(eq(b,0),d2(0))))
const cInterior=(i,j)=>via(table[i*2+j],mp(eq(y,j),mp(eq(r,i),mp(neg(eq(b,0)),mp(neg(eq(a,0)),d1(2+i*2+j))))),table[j*2+i],i===j?'rfl':i===0?'hyp':sym(),sym(mp(eq(r,i),mp(eq(y,j),mp(neg(eq(a,0)),mp(neg(eq(b,0)),d2(2+j*2+i)))))))
const remOne=(r,h='hyp')=>eqLE(r,1,h,pos(r))
const cCaseR=(r,no,yes)=>cases(eq(t,c),eq(r,0),no,have(eq(r,1),remOne(r),yes))
lemma('scope_bw_comm_digit',[...table,a,b,r,y,t,c],[eq(f1,f2),le(r,1),le(y,1),D(table,a,b,r,y,t),D(table,b,a,y,r,c)],eq(t,c),cases(eq(t,c),eq(a,0),cLeft,cases(eq(t,c),eq(b,0),cRight,cCaseR(r,cCaseR(y,cInterior(0,0),cInterior(0,1)),cCaseR(y,cInterior(1,0),cInterior(1,1))))))
const cRead=(n,m,z,w,k,p,q,t,u,x,c)=>apply('scope_bw_comm_digit',[...table,a,b,r,y,t,c],['hyp',unsucc(r,1,remBound(a,2,r,posSucc(1),'hyp')),unsucc(y,1,remBound(b,2,y,posSucc(1),'hyp')),at(table,n,m,z,k,p,a,b,q,r,y,t),at(table,m,n,w,k,p,b,a,x,y,r,c,'hyp',['hyp','hyp','hyp',alignQ(w,k,p,u,x)])])
const commEqDigits=gen(k,gens([p,q,t,u,x,c],intros(6,readQ(n,p,a,readQ(m,p,b,readR(a,2,r,readR(b,2,y,cRead(n,m,z,w,k,p,q,t,u,x,c))))))))
lemma('scope_bw_comm_exact',[...table,n,m,z,w],[eq(f1,f2),B(table,n,m,z),B(table,m,n,w)],eq(z,w),inj(z,w,commEqDigits))
const sd1=ds(table,a,b,r,y,t),sd2=ds(table,a,b,r,y,c)
const sd=(i,j)=>via(table[i*2+j],mp(eq(y,j),mp(eq(r,i),mp(neg(eq(b,0)),mp(neg(eq(a,0)),projection(2+i*2+j,sd1))))),sym(mp(eq(y,j),mp(eq(r,i),mp(neg(eq(b,0)),mp(neg(eq(a,0)),projection(2+i*2+j,sd2)))))))
const sdLeft=via(mul(f1,y),mp(eq(a,0),projection(0,sd1)),sym(mp(eq(a,0),projection(0,sd2))))
const sdRight=via(mul(f2,r),mp(eq(b,0),projection(1,sd1)),sym(mp(eq(b,0),projection(1,sd2))))
lemma('scope_bw_same_digit',[...table,a,b,r,y,t,c],[le(r,1),le(y,1),D(table,a,b,r,y,t),D(table,a,b,r,y,c)],eq(t,c),cases(eq(t,c),eq(a,0),sdLeft,cases(eq(t,c),eq(b,0),sdRight,cCaseR(r,cCaseR(y,sd(0,0),sd(0,1)),cCaseR(y,sd(1,0),sd(1,1))))))
const [A,C,E,N,M,Zv,Wv,pk,qk,rk,ak,bk,ck]=vars('bitRecA bitRecB bitRecD bitRecN bitRecM bitRecZ bitRecW bitRecP bitRecQ bitRecR bitRecAq bitRecBq bitRecC')
const bit=(a,n)=>add(mul(2,n),a)
const bitPowerEq=(k,h,p)=>via(mul(h,2),nextPower(2,k,h,p,'hyp','hyp'),'ring')
const bitShiftQ=(n,d,k,h,p,q)=>change(t=>Q(bit(d,n),t,q),mul(2,h),p,sym(bitPowerEq(k,h,p)),apply('scope_bit_digit_bit_quot',[n,d,h,q],['hyp',powPos(2,k,h,posSucc(1),'hyp'),'hyp']))
const bitShiftR=(n,d,k,u,x,c,h,j,y)=>{const [Pp,Qq,Rr,Pa,Qa,Ra]=vars('sP sQ sR sA sX sY');return invoke([Pp,Qq,Rr,Pa,Qa,Ra],[P(2,s(k),Pp),Q(bit(d,n),Pp,Qq),R(Qq,2,Rr),P(2,k,Pa),Q(n,Pa,Qa),R(Qa,2,Ra)],eq(Rr,Ra),[u,x,c,h,j,y],Array(6).fill('hyp'),apply('scope_bit_digit_bit_succ',[k,d,n],['hyp']))}
const [NL,ML,ZL,WL]=[N,M,Zv,Wv]
const digitHi=via(rk,apply('scope_bw_same_digit',[...table,a,b,r,y,t,rk],[unsucc(r,1,remBound(a,2,r,posSucc(1),'hyp')),unsucc(y,1,remBound(b,2,y,posSucc(1),'hyp')),at(table,bit(A,NL),bit(C,ML),WL,s(k),p,a,b,q,r,y,t,'hyp',['hyp',bitShiftQ(NL,A,k,h,p,a),bitShiftQ(ML,C,k,h,p,b)]),at(table,NL,ML,ZL,k,h,a,b,j,r,y,rk)]),sym(bitShiftR(ZL,E,k,u,x,c,h,j,rk)))
const highProof=gens([p,q,t,u,x,c],intros(6,readPower(2,k,h,readQ(NL,h,a,readQ(ML,h,b,readQ(ZL,h,j,readR(a,2,r,readR(b,2,y,readR(j,2,rk,digitHi)))))))))
const recHyps=[le(A,1),le(C,1),le(E,1),B(table,NL,ML,ZL),B(table,bit(A,NL),bit(C,ML),WL)]
lemma('scope_bw_bit_rec_high',[...table,NL,ML,ZL,WL,A,C,E,k],recHyps,digitEqAt(WL,bit(E,ZL),s(k)),highProof)
const truthFs=(F,a,b,t)=>digitPairs.map(([i,j])=>impl(eq(a,i),eq(b,j),eq(t,F[i*2+j])))
const cmpTruth=(i,j)=>via(table[i*2+j],mp(eq(y,j),mp(eq(r,i),projection(i*2+j,truthFs(table,r,y,t)))),sym(mp(eq(y,j),mp(eq(r,i),projection(i*2+j,truthFs(table,r,y,c))))))
lemma('scope_bw_truth_unique',[...table,r,y,t,c],[le(r,1),le(y,1),truth(table,r,y,t),truth(table,r,y,c)],eq(t,c),cCaseR(r,cCaseR(y,cmpTruth(0,0),cmpTruth(0,1)),cCaseR(y,cmpTruth(1,0),cmpTruth(1,1))))
const in0=([i,j])=>intros(2,mp(eq(y,j),mp(eq(r,i),mp(neg(eq(b,0)),mp(neg(eq(a,0)),projection(2+i*2+j,ds(table,a,b,r,y,t)))))))
lemma('scope_bw_truth_interior',[...table,a,b,r,y,t],[neg(eq(a,0)),neg(eq(b,0)),D(table,a,b,r,y,t)],truth(table,r,y,t),both(in0([0,0]),both(in0([0,1]),both(in0([1,0]),in0([1,1])))))
const quotientOne0=(n,p,q)=>apply('scope_bit14_div_one',[n,q],[change(t=>Q(n,t,q),p,1,zeroPower(2,p,'hyp'),'hyp')])
const digitZero=(n,p,q,r)=>change(t=>R(t,2,r),q,n,quotientOne0(n,p,q),'hyp')
const q1=n=>apply('division_quotient',[n,1,n,0],[both(posSucc(0),'ring')])
const rBit=(a,n)=>apply('division_remainder',[bit(a,n),2,n,a],[both(succLe(a,1),'rfl')])
const lowGraph=at(table,bit(A,NL),bit(C,ML),WL,0,1,bit(A,NL),bit(C,ML),WL,A,C,t,'hyp',[use('power_start',2),q1(bit(A,NL)),q1(bit(C,ML)),q1(WL),rBit(A,NL),rBit(C,ML),digitZero(WL,p,q,t)])
const lowTruth0=apply('scope_bw_truth_read',[...table,bit(A,NL),bit(C,ML),A,C,t],['hyp',rBit(A,NL),rBit(C,ML),lowGraph])
const lowTruthN=apply('scope_bw_truth_interior',[...table,bit(A,NL),bit(C,ML),A,C,t],['hyp','hyp',lowGraph])
const lowCmp=pf=>via(E,apply('scope_bw_truth_unique',[...table,A,C,t,E],['hyp','hyp',pf,'hyp']),sym(invoke([r],[R(bit(E,ZL),2,r)],eq(r,E),[c],[digitZero(bit(E,ZL),u,x,c)],apply('scope_bit14_mod_two',[E,ZL],['hyp']))))
const lowProof=pf=>gens([p,q,t,u,x,c],intros(6,lowCmp(pf)))
const bv=[...table,NL,ML,ZL,WL,A,C,E]
lemma('scope_bw_bit_rec_low0',bv,[...recHyps,eq(f0,0),truth(table,A,C,E)],digitEqAt(WL,bit(E,ZL),0),lowProof(lowTruth0))
lemma('scope_bw_bit_rec_lown',bv,[...recHyps,neg(eq(bit(A,NL),0)),neg(eq(bit(C,ML),0)),truth(table,A,C,E)],digitEqAt(WL,bit(E,ZL),0),lowProof(lowTruthN))
const highStep=apply('scope_bw_bit_rec_high',[...bv,k])
lemma('scope_bw_bit_exact',bv,[...recHyps,eq(f0,0),truth(table,A,C,E)],eq(WL,bit(E,ZL)),inj(WL,bit(E,ZL),induct(k,apply('scope_bw_bit_rec_low0',bv),highStep)))
lemma('scope_bw_bit_nonzero_exact',bv,[...recHyps,neg(eq(bit(A,NL),0)),neg(eq(bit(C,ML),0)),truth(table,A,C,E)],eq(WL,bit(E,ZL)),inj(WL,bit(E,ZL),induct(k,apply('scope_bw_bit_rec_lown',bv),highStep)))
export const helpers=[...prior,...[...entries].filter(([id])=>id.startsWith('scope_bw_')).map(([id,r])=>[id,r.formula,r.script])]
