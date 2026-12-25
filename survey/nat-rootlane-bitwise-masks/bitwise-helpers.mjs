import {remIs,readRem} from "../../tools/parity.mjs"
import {readLog} from "../../tools/logarithm.mjs"
import {pos,forward,reverse} from '../../tools/divisibility.mjs'
import {helpers as prior,digitGoal,digitEqAt} from '../nat-bit14/testbit-helpers.mjs'
import {entries,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,ex,gens,gen,intro,intros,mp,both,left,right,unpack,obtain,witness,gap,via,sym,rw,lemma,apply,use,have,invoke,spec,cases,absurd,induct,congr} from '../../tools/calculus.mjs'
import {refl,zero,plus,times,weaken,change,convert,ltLe,leLt,posSucc,posPred,succLe,strict,unsucc,notLt,eqLE,ne,conflict,fromEq,notLe,trans,timesLt,plusLt,cancel,prev} from '../../tools/order.mjs'
import {onePower,nextPower,zeroPower,sumPower,stepPower} from "../../tools/power.mjs"
import {powPos} from "../../tools/fact.mjs"
import {power as P,quotient as Q,remainder as R,log as L,even as Ev} from '../../tools/graphs.mjs'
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
const [I,J,K,X,Y,S,T,U,V,R1,R2,R3,R4,R5,Q1,Q2,Q3,Q4,Q5]=vars('assocN assocM assocK assocX assocY assocZ assocW assocU assocV assocR1 assocR2 assocR3 assocR4 assocR5 assocQ1 assocQ2 assocQ3 assocQ4 assocQ5')
const assocSmall=(a,r)=>unsucc(r,1,remBound(a,2,r,posSucc(1),'hyp'))
const truthAtCase=(F,r,s,t,i,j,er='hyp',es='hyp',d='hyp')=>mp(eq(s,j),mp(eq(r,i),projection(i*2+j,truthFs(F,r,s,t),d),er),es)
const orT=[0,1,1,1],andT=[0,0,0,1],xorT=[0,1,1,0]
const assocDigit=(F)=>{
 const target=eq(t,c)
 const branch=(i,j,k)=>{const x=F[i*2+j],y=F[j*2+k],out=F[x*2+k],out2=F[i*2+y];if(out!==out2)throw Error('nonassoc');return have(eq(X,x),truthAtCase(F,r,yv, X,i,j),have(eq(Y,y),truthAtCase(F,yv,R3,Y,j,k),via(out,truthAtCase(F,X,R3,t,x,k),sym(truthAtCase(F,r,Y,c,i,y)))))}
 const yv=y
 const split=(rv,yes,no)=>cases(target,eq(rv,0),yes,have(eq(rv,1),remOne(rv),no))
 return split(r,split(y,split(R3,branch(0,0,0),branch(0,0,1)),split(R3,branch(0,1,0),branch(0,1,1))),split(y,split(R3,branch(1,0,0),branch(1,0,1)),split(R3,branch(1,1,0),branch(1,1,1))))
}
const assocHyp=F=>[le(r,1),le(y,1),le(R3,1),truth(F,r,y,X),truth(F,y,R3,Y),truth(F,X,R3,t),truth(F,r,Y,c)]
lemma('scope_bw_or_assoc_digit',[r,y,R3,X,Y,t,c],assocHyp(orT),eq(t,c),assocDigit(orT))
lemma('scope_bw_and_assoc_digit',[r,y,R3,X,Y,t,c],assocHyp(andT),eq(t,c),assocDigit(andT))
const assocRead=(F,name)=>apply(name,[R1,R2,R3,R4,R5,t,c],[assocSmall(Q1,R1),assocSmall(Q2,R2),assocSmall(Q3,R3),atTruth(F,I,J,X,k,p,Q1,Q2,Q4,R1,R2,R4,'hyp','rfl'),atTruth(F,J,K,Y,k,p,Q2,Q3,Q5,R2,R3,R5,'hyp','rfl'),atTruth(F,X,K,S,k,p,Q4,Q3,q,R4,R3,t,'hyp','rfl'),atTruth(F,I,Y,T,k,p,Q1,Q5,x,R1,R5,c,'hyp','rfl',['hyp','hyp','hyp',alignQ(T,k,p,u,x)])])
const assocProof=(F,name)=>gen(k,gens([p,q,t,u,x,c],intros(6,readQ(I,p,Q1,readQ(J,p,Q2,readQ(K,p,Q3,readQ(X,p,Q4,readQ(Y,p,Q5,readR(Q1,2,R1,readR(Q2,2,R2,readR(Q3,2,R3,readR(Q4,2,R4,readR(Q5,2,R5,assocRead(F,name))))))))))))))
const assocGraphHyp=F=>[B(F,I,J,X),B(F,J,K,Y),B(F,X,K,S),B(F,I,Y,T)]
lemma('scope_bw_or_assoc',[I,J,K,X,Y,S,T],assocGraphHyp(orT),eq(S,T),inj(S,T,assocProof(orT,'scope_bw_or_assoc_digit')))
lemma('scope_bw_and_assoc',[I,J,K,X,Y,S,T],assocGraphHyp(andT),eq(S,T),inj(S,T,assocProof(andT,'scope_bw_and_assoc_digit')))
const xorTruth=atTruth(xorT,n,m,z,0,1,n,m,z,r,y,t,'hyp','rfl',[use('power_start',2),q1(n),q1(m),q1(z)])
const xorModSum=invoke([X,R1,R2,Y],[R(add(n,m),2,X),R(n,2,R1),R(m,2,R2),R(add(R1,R2),2,Y)],eq(X,Y),[c,r,y,j],Array(4).fill('hyp'),apply('scope_bit14_bodd_add',[n,m]))
const remClosed=(i,j,r)=>apply('division_remainder',[i+j,2,(i+j===2)?1:0,(i+j)%2],[both((i+j)%2===0?posSucc(1):refl(2),'ring')])
const xorModBranch=(i,jj)=>{const d=(i+jj)%2;const same=apply('remainder_unique',[i+jj,2,j,d],[change(t=>R(t,2,j),add(r,y),i+jj,rw(r,i,'hyp',rw(y,jj,'hyp')),'hyp'),remClosed(i,jj,j)]);return via(d,truthAtCase(xorT,r,y,t,i,jj,'hyp','hyp',xorTruth),j,sym(same),sym(xorModSum))}
const xorModProof=readR(n,2,r,readR(m,2,y,readR(add(r,y),2,j,cases(eq(t,c),eq(r,0),cases(eq(t,c),eq(y,0),xorModBranch(0,0),have(eq(y,1),eqLE(y,1,assocSmall(m,y),pos(y)),xorModBranch(0,1))),have(eq(r,1),eqLE(r,1,assocSmall(n,r),pos(r)),cases(eq(t,c),eq(y,0),xorModBranch(1,0),have(eq(y,1),eqLE(y,1,assocSmall(m,y),pos(y)),xorModBranch(1,1))))))))
lemma('scope_bw_xor_mod_two',[n,m,z,t,c],[B(xorT,n,m,z),R(z,2,t),R(add(n,m),2,c)],eq(t,c),xorModProof)
const bitTruthClosed=(i)=>{const d=1-i;const no=(a,b)=>absurd(mp(eq(0,1),ne(0,1,posSucc(0)),a===0?'hyp':sym()));const branch=(a,b)=>intros(2,xorT[a*2+b]===d?'rfl':i!==a?no(i,a):no(1,b));return both(branch(0,0),both(branch(0,1),both(branch(1,0),branch(1,1))))}
const xorOneResult=(i)=>apply('scope_bw_bit_exact',[...xorT,k,0,u,z,i,1,1-i],[i===0?zero(1):refl(1),refl(1),(1-i)===0?zero(1):refl(1),'hyp',change(t=>B(xorT,bit(i,k),t,z),1,bit(1,0),'ring',change(t=>B(xorT,t,1,z),n,bit(i,k),'hyp','hyp')),'rfl',bitTruthClosed(i)])
const xorOneEven=via(bit(1,u),xorOneResult(0),bit(1,k),rw(u,k,apply('scope_bw_right_zero_true',[...xorT,k,u],['hyp','rfl'])),rw(n,bit(0,k),'hyp'))
lemma('scope_bw_xor_one_even',[n,k,z,u],[eq(n,bit(0,k)),B(xorT,n,1,z),B(xorT,k,0,u)],eq(z,s(n)),xorOneEven)
const xorOneOdd=via(s(bit(0,u)),congr(t,s(t),z,bit(0,u),xorOneResult(1)),s(bit(0,k)),rw(u,k,apply('scope_bw_right_zero_true',[...xorT,k,u],['hyp','rfl'])),rw(n,bit(1,k),'hyp'))
lemma('scope_bw_xor_one_odd',[n,k,z,u],[eq(n,bit(1,k)),B(xorT,n,1,z),B(xorT,k,0,u)],eq(s(z),n),xorOneOdd)
const [ta,tb,tc,tx,ty,tz,tv,tr,ts,tt,ti,tj,tk,tu,qa,qb,qc,qx,qy,qz,qv,pp,kk]=vars('triA triB triC triX triY triZ triV triRA triRB triRC triRX triRY triRZ triRV triQA triQB triQC triQX triQY triQZ triQV triP triK')
const triHs=[B(xorT,ta,tb,tx),B(xorT,tb,tc,ty),B(xorT,tc,ta,tz),B(xorT,tx,tc,tv)]
const triTruths=[truth(xorT,tr,ts,ti),truth(xorT,ts,tt,tj),truth(xorT,tt,tr,tk),truth(xorT,ti,tt,tu)]
const triBound=[le(tr,1),le(ts,1),le(tt,1)]
const triSelect=(a,b,c,pf)=>{
 const x=xorT[a*2+b],y=xorT[b*2+c],z=xorT[c*2+a],v=xorT[x*2+c]
 return have(eq(ti,x),truthAtCase(xorT,tr,ts,ti,a,b),have(eq(tj,y),truthAtCase(xorT,ts,tt,tj,b,c),have(eq(tk,z),truthAtCase(xorT,tt,tr,tk,c,a),have(eq(tu,v),truthAtCase(xorT,ti,tt,tu,x,c),pf(a,b,c,x,y,z,v)))))
}
const triCase=(goal,pf)=>{const split=(r,yes,no)=>cases(goal,eq(r,0),yes,have(eq(r,1),remOne(r),no));return split(tr,split(ts,split(tt,triSelect(0,0,0,pf),triSelect(0,0,1,pf)),split(tt,triSelect(0,1,0,pf),triSelect(0,1,1,pf))),split(ts,split(tt,triSelect(1,0,0,pf),triSelect(1,0,1,pf)),split(tt,triSelect(1,1,0,pf),triSelect(1,1,1,pf))))}
const triBad=(v,actual)=>absurd(mp(eq(0,1),ne(0,1,posSucc(0)),via(tu,sym(v===0?'hyp':'hyp'), 'hyp')))
const triHighGoal=conj(eq(tj,tr),eq(tk,ts),eq(ti,tt))
const highBranch=(a,b,c,x,y,z,v)=>v===1?absurd(mp(eq(0,1),ne(0,1,posSucc(0)),via(tu,sym(), 'hyp'))):both(via(y,'hyp',sym()),both(via(z,'hyp',sym()),via(x,'hyp',sym())))
lemma('scope_bw_xor_tri_high_bits',[tr,ts,tt,ti,tj,tk,tu],[...triBound,...triTruths,eq(tu,0)],triHighGoal,triCase(triHighGoal,highBranch))
const triTopGoal=impl(neg(and(eq(tr,1),eq(tj,0))),neg(and(eq(ts,1),eq(tk,0))),neg(and(eq(tt,1),eq(ti,0))),'bot')
const topBranch=(a,b,c,x,y,z,v)=>{if(v===0)return intros(3,mp(eq(0,1),ne(0,1,posSucc(0)),via(tu,sym(),'hyp')));if(a===1&&y===0)return intros(3,mp(and(eq(tr,1),eq(tj,0)),'hyp',both('hyp','hyp')));if(b===1&&z===0)return intros(3,mp(and(eq(ts,1),eq(tk,0)),'hyp',both('hyp','hyp')));if(c===1&&x===0)return intros(3,mp(and(eq(tt,1),eq(ti,0)),'hyp',both('hyp','hyp')));throw Error('unexpected top branch')}
lemma('scope_bw_xor_tri_top_bits',[tr,ts,tt,ti,tj,tk,tu],[...triBound,...triTruths,eq(tu,1)],triTopGoal,triCase(triTopGoal,topBranch))
const triNums=[ta,tb,tc,tx,ty,tz,tv],triQs=[qa,qb,qc,qx,qy,qz,qv],triRs=[tr,ts,tt,ti,tj,tk,tu]
const digitValue=(n,k,p,q,r,d,pf='hyp')=>{const [Pp,Qp,Rp]=vars('triDP triDQ triDR');return invoke([Pp,Qp,Rp],[P(2,k,Pp),Q(n,Pp,Qp),R(Qp,2,Rp)],eq(Rp,d),[p,q,r],Array(3).fill('hyp'),pf)}
const triGraphReads=(k,p,qq,rr)=>[atTruth(xorT,ta,tb,tx,k,p,qq[0],qq[1],qq[3],rr[0],rr[1],rr[3],'hyp','rfl'),atTruth(xorT,tb,tc,ty,k,p,qq[1],qq[2],qq[4],rr[1],rr[2],rr[4],'hyp','rfl'),atTruth(xorT,tc,ta,tz,k,p,qq[2],qq[0],qq[5],rr[2],rr[0],rr[5],'hyp','rfl'),atTruth(xorT,tx,tc,tv,k,p,qq[3],qq[2],qq[6],rr[3],rr[2],rr[6],'hyp','rfl')]
const triAtProof=(id,d)=>apply(id,[...triRs],[...triQs.slice(0,3).map((q,i)=>assocSmall(q,triRs[i])),...triGraphReads(kk,pp,triQs,triRs),digitValue(tv,kk,pp,qv,tu,d)])
const triAtArgs=[...triNums,kk,pp,...triQs,...triRs]
const triAtHs=d=>[...triHs,digitGoal(tv,kk,d),P(2,kk,pp),...triNums.map((n,i)=>Q(n,pp,triQs[i])),...triQs.map((q,i)=>R(q,2,triRs[i]))]
lemma('scope_bw_xor_tri_high_at',triAtArgs,triAtHs(0),triHighGoal,triAtProof('scope_bw_xor_tri_high_bits',0))
lemma('scope_bw_xor_tri_top_at',triAtArgs,triAtHs(1),triTopGoal,triAtProof('scope_bw_xor_tri_top_bits',1))
const triReadAll=(k,p,qq,rr,known,f)=>{for(let i=6;i>=0;i--)if(!known.includes(i))f=readQ(triNums[i],p,qq[i],readR(qq[i],2,rr[i],f));return f}
const pairI=[[4,0],[5,1],[3,2]]
const triHighNames=['scope_bw_xor_high_a','scope_bw_xor_high_b','scope_bw_xor_high_c']
const triHighPair=(idx)=>{const [l,r]=pairI[idx],qq=[...triQs],rr=[...triRs];qq[l]=q;qq[r]=x;rr[l]=t;rr[r]=c;const fields=[eq(rr[4],rr[0]),eq(rr[5],rr[1]),eq(rr[3],rr[2])];const proof=projection(idx,fields,apply('scope_bw_xor_tri_high_at',[...triNums,kk,p,...qq,...rr]));return gens([p,q,t,u,x,c],intros(6,have(Q(triNums[r],p,x),alignQ(triNums[r],kk,p,u,x),triReadAll(kk,p,qq,rr,[l,r],proof))))}
for(let i=0;i<3;i++)lemma(triHighNames[i],[...triNums,kk],[...triHs,digitGoal(tv,kk,0)],digitEqAt(triNums[pairI[i][0]],triNums[pairI[i][1]],kk),triHighPair(i))
const [p2,q2,r2]=vars('digitValP digitValQ digitValR')
const digitValProof=gens([p2,q2,r2],intros(3,via(r,apply('remainder_unique',[q,2,r2,r],[change(t=>R(t,2,r2),q2,q,apply('quotient_unique',[n,p,q2,q],[alignQ(n,k,p,p2,q2),'hyp']),'hyp'),'hyp']),'hyp')))
lemma('scope_bw_digit_value',[n,k,p,q,r,d],[P(2,k,p),Q(n,p,q),R(q,2,r),eq(r,d)],digitGoal(n,k,d),digitValProof)
const highFalse=j=>apply('scope_bit_digit_false_lt',[tv,j],[gen(p,intro(apply('lt_pow_at_log',[2,tv,kk,j,p],[refl(2),'hyp','hyp','hyp'])))])
const hEq=i=>gen(j,intro(apply(triHighNames[i],[...triNums,j],[...triHs.map(()=> 'hyp'),highFalse(j)])))
const triLess=pairI.map(([l,r])=>lt(triNums[l],triNums[r]))
const topNeg=i=>{const [l,r]=pairI[i],out=triNums[l],operand=triNums[r],a=triRs[r],b=triRs[l],pr1=left(eq(b,0)),pr0=right(eq(a,1));const less=apply('scope_bit_digit_lex_lt',[out,operand,kk],[apply('scope_bw_digit_value',[out,kk,pp,triQs[l],b,0],['hyp','hyp','hyp',pr0]),apply('scope_bw_digit_value',[operand,kk,pp,triQs[r],a,1],['hyp','hyp','hyp',pr1]),hEq(i)]);return intro(mp(triLess[i],'hyp',less))}
const topContra=mp(neg(and(eq(tt,1),eq(ti,0))),mp(neg(and(eq(ts,1),eq(tk,0))),mp(neg(and(eq(tr,1),eq(tj,0))),apply('scope_bw_xor_tri_top_at',triAtArgs,[...triHs.map(()=> 'hyp'),apply('scope_bit_digit_highest_at_log',[tv,kk])]),topNeg(0)),topNeg(1)),topNeg(2))
const triOrderProof=readLog(2,tv,kk,readPower(2,kk,pp,triReadAll(kk,pp,triQs,triRs,[],topContra)))
lemma('scope_bw_xor_trichotomy',[...triNums],[...triHs,neg(eq(tv,0)),...triLess.map(neg)],'bot',triOrderProof)
const zidx=v("zeroBitIndex")
const zeroGraphDigit=gen(zidx,gens([p,q,r],intros(3,apply('remainder_zero',[2,r],[change(t=>R(t,2,r),q,0,apply('quotient_zero',[p,q],[change(t=>Q(t,p,q),tv,0,'hyp','hyp')]),'hyp')]))))
const zeroDigitAt=j=>invoke([u],[],digitGoal(tv,u,0),[j],[],zeroGraphDigit)
const allYeqA=gen(j,apply(triHighNames[0],[...triNums,j],[...triHs.map(()=> 'hyp'),zeroDigitAt(j)]))
const tvNonzero=intro(mp(lt(ta,ta),use('lt_irrefl',ta),change(t=>lt(ta,t),ty,ta,inj(ty,ta,allYeqA),'hyp')))
const [zPrime]=vars('xorLTZprime')
const zComm=apply('scope_bw_comm_exact',[...xorT,tc,ta,tz,zPrime],['rfl','hyp','hyp'])
const noZ=intro(mp(lt(zPrime,tb),'hyp',change(t=>lt(t,tb),tz,zPrime,zComm,'hyp')))
const noY=intro(conflict(ta,ty,'hyp',weaken(ty,ta,'hyp')))
lemma('scope_bw_lt_xor_cases',[...triNums,zPrime],[...triHs,B(xorT,ta,tc,zPrime),lt(ta,ty),neg(lt(zPrime,tb)),neg(lt(tx,tc))],'bot',apply('scope_bw_xor_trichotomy',triNums,[...triHs.map(()=> 'hyp'),tvNonzero,noY,noZ,'hyp']))
const [aa,bbn,zz,exp,pow,lidx,lp,lq,lx,ly,lr,ls,ltv]=vars('bdA bdB bdZ bdK bdP bdL bdLP bdLQ bdLX bdLY bdLR bdLS bdLT')
const lLe=notLt(lidx,exp,intro(conflict(zz,pow,apply('lt_pow_at_log',[2,zz,lidx,exp,pow],[refl(2),'hyp','hyp','hyp']),'hyp')))
const posZ=pos(zz,intro(conflict(0,pow,powPos(2,exp,pow,posSucc(1),'hyp'),change(t=>le(pow,t),zz,0,'hyp','hyp'))))
const zzNZ=intro(mp(lt(0,0),use('lt_irrefl',0),change(t=>lt(0,t),zz,0,'hyp',posZ)))
const lowerPow=apply('power_mono_exponent',[2,exp,lidx,pow,lp],[posSucc(1),lLe,'hyp','hyp'])
const smallDigit=n=>apply('scope_bit_digit_false_lt_known',[n,lidx,lp,n===aa?lq:lx,n===aa?lr:ls],['hyp',ltLe(n,pow,lp,'hyp',lowerPow),'hyp','hyp'])
const topDigit=invoke([u,q,r],[P(2,lidx,u),Q(zz,u,q),R(q,2,r)],eq(r,1),[lp,ly,ltv],Array(3).fill('hyp'),apply('scope_bit_digit_highest_at_log',[zz,lidx],[zzNZ,'hyp']))
const topZero=truthAtCase(orT,lr,ls,ltv,0,0,smallDigit(aa),smallDigit(bbn),atTruth(orT,aa,bbn,zz,lidx,lp,lq,lx,ly,lr,ls,ltv,'hyp','rfl'))
const boundContra=mp(eq(0,1),ne(0,1,posSucc(0)),via(ltv,sym(topZero),topDigit))
const boundProof=['dne',intro(have(le(pow,zz),notLt(zz,pow),readLog(2,zz,lidx,readPower(2,lidx,lp,readQ(aa,lp,lq,readQ(bbn,lp,lx,readQ(zz,lp,ly,readR(lq,2,lr,readR(lx,2,ls,readR(ly,2,ltv,boundContra))))))))))]
lemma('scope_bw_or_bound',[aa,bbn,zz,exp,pow],[P(2,exp,pow),lt(aa,pow),lt(bbn,pow),B(orT,aa,bbn,zz)],lt(zz,pow),boundProof)
const [mexp,mpow,spow]=vars('appM appR appS')
const prodPow= samePower(2,add(exp,mexp),mul(pow,mpow),spow,sumPower(2,exp,mexp,pow,mpow,'hyp','hyp'),'hyp')
const appYlt=change(t=>lt(mul(bbn,pow),t),mul(mpow,pow),spow,via(mul(pow,mpow),'ring',prodPow),timesLt(bbn,mpow,pow,pow,'hyp',powPos(2,exp,pow,posSucc(1),'hyp'),refl(pow)))
const appXlt=ltLe(aa,pow,spow,'hyp',apply('power_mono_exponent',[2,exp,add(exp,mexp),pow,spow],[posSucc(1),witness(mexp,'rfl'),'hyp','hyp']))
lemma('scope_bw_append_lt',[aa,bbn,exp,mexp,pow,mpow,spow,zz],[P(2,exp,pow),P(2,mexp,mpow),P(2,add(exp,mexp),spow),lt(aa,pow),lt(bbn,mpow),B(orT,mul(bbn,pow),aa,zz)],lt(zz,spow),apply('scope_bw_or_bound',[mul(bbn,pow),aa,zz,add(exp,mexp),spow],['hyp',appYlt,appXlt,'hyp']))
const half=n=>remIs(n,2,0)
const halfEven=(n,p)=>reverse(Ev(n),half(n),use('nat_even_iff',n),p)
const evenHalf=(n,p)=>forward(Ev(n),half(n),use('nat_even_iff',n),p)
const halfZtoSum=gen(r,intro(readR(z,2,t,via(t,sym(apply('scope_bw_xor_mod_two',[n,m,z,t,r])),readRem(z,2,0,t,evenHalf(z,'hyp'))))))
const halfSumtoZ=gen(t,intro(readR(add(n,m),2,r,via(r,apply('scope_bw_xor_mod_two',[n,m,z,t,r]),readRem(add(n,m),2,0,r,evenHalf(add(n,m),'hyp'))))))
const sameE=['iff',Ev(n),Ev(m)]
lemma('scope_bw_even_xor',[n,m,z],[B(xorT,n,m,z)],['iff',Ev(z),sameE],both(intro(forward(Ev(add(n,m)),sameE,use('nat_even_add',n,m),halfEven(add(n,m),halfZtoSum))),intro(have(Ev(add(n,m)),reverse(Ev(add(n,m)),sameE,use('nat_even_add',n,m)),halfEven(z,halfSumtoZ)))))
const [ix,jx,px,qx2,sx,rx,delta,dp]=vars('maskIx maskJx maskPx maskQx maskSx maskRx maskD maskDP')
const pxEq=samePower(2,jx,px,qx2,change(t=>P(2,t,px),ix,jx,'hyp','hyp'),'hyp')
const qOneMask=apply('quotient_unique',[px,qx2,sx,1],['hyp',apply('division_quotient',[px,qx2,1,0],[both(powPos(2,jx,qx2,posSucc(1),'hyp'),via(qx2,'ring',sym(pxEq)))])])
const digitOne=invoke([u],[R(1,2,u)],eq(u,1),[rx],[change(t=>R(t,2,rx),sx,1,qOneMask,'hyp')],use('scope_bit14_rem_one'))
lemma('scope_bw_power_digit_at',[ix,jx,px,qx2,sx,rx],[P(2,ix,px),P(2,jx,qx2),eq(ix,jx),Q(px,qx2,sx),R(sx,2,rx)],eq(rx,1),digitOne)
const expMaskEq=via(add(s(jx),delta),'ring','hyp')
const powerMaskProd= samePower(2,ix,mul(qx2,mul(dp,2)),px,change(t=>P(2,t,mul(qx2,mul(dp,2))),add(jx,s(delta)),ix,expMaskEq,sumPower(2,jx,s(delta),qx2,mul(dp,2),'hyp',stepPower(2,delta,dp,'hyp'))),'hyp')
const qMask=apply('quotient_unique',[px,qx2,sx,mul(dp,2)],['hyp',apply('division_quotient',[px,qx2,mul(dp,2),0],[both(powPos(2,jx,qx2,posSucc(1),'hyp'),via(mul(qx2,mul(dp,2)),'ring',powerMaskProd))])])
const rMask=apply('remainder_unique',[sx,2,rx,0],['hyp',change(t=>R(t,2,0),mul(2,dp),sx,via(mul(dp,2),'ring',sym(qMask)),apply('division_remainder',[mul(2,dp),2,dp,0],[both(posSucc(1),'ring')]))])
lemma('scope_bw_power_digit_lower',[ix,jx,px,qx2,sx,rx],[P(2,ix,px),P(2,jx,qx2),lt(jx,ix),Q(px,qx2,sx),R(sx,2,rx)],eq(rx,0),gap(delta,s(jx),ix,readPower(2,delta,dp,rMask)))
const highMask=apply('scope_bit_digit_false_lt_known',[px,jx,qx2,sx,rx],['hyp',apply('power_strict_exponent',[2,ix,jx,px,qx2],[refl(2),'hyp','hyp','hyp']),'hyp','hyp'])
lemma('scope_bw_power_digit_higher',[ix,jx,px,qx2,sx,rx],[P(2,ix,px),P(2,jx,qx2),lt(ix,jx),Q(px,qx2,sx),R(sx,2,rx)],eq(rx,0),highMask)
const maskNot=cases(eq(rx,0),lt(jx,ix),apply('scope_bw_power_digit_lower',[ix,jx,px,qx2,sx,rx]),apply('scope_bw_power_digit_higher',[ix,jx,px,qx2,sx,rx],['hyp','hyp',strict(ix,jx,notLt(jx,ix),intro(mp(eq(jx,ix),'hyp',sym()))),'hyp','hyp']))
lemma('scope_bw_power_digit_away',[ix,jx,px,qx2,sx,rx],[P(2,ix,px),P(2,jx,qx2),neg(eq(jx,ix)),Q(px,qx2,sx),R(sx,2,rx)],eq(rx,0),maskNot)
const andRight0=cases(eq(t,0),eq(r,0),truthAtCase(andT,r,y,t,0,0),have(eq(r,1),remOne(r),truthAtCase(andT,r,y,t,1,0)))
lemma('scope_bw_mask_right_zero',[r,y,t],[le(r,1),eq(y,0),truth(andT,r,y,t)],eq(t,0),andRight0)
const andRight1=cases(eq(t,r),eq(r,0),via(0,truthAtCase(andT,r,y,t,0,1),sym()),have(eq(r,1),remOne(r),via(1,truthAtCase(andT,r,y,t,1,1),sym())))
lemma('scope_bw_mask_right_one',[r,y,t],[le(r,1),eq(y,1),truth(andT,r,y,t)],eq(t,r),andRight1)
const [mQ,mA,mB,mZ,mR,mS,mT]=vars('maskP maskQn maskQp maskQz maskRn maskRp maskRz')
const maskHs=[P(2,ix,px),digitGoal(n,ix,d),B(andT,n,px,z)]
const maskAtHs=[P(2,jx,mQ),Q(n,mQ,mA),Q(px,mQ,mB),Q(z,mQ,mZ),R(mA,2,mR),R(mB,2,mS),R(mZ,2,mT)]
const maskTruth=atTruth(andT,n,px,z,jx,mQ,mA,mB,mZ,mR,mS,mT,'hyp','rfl')
const maskPowBit1=apply('scope_bw_power_digit_at',[ix,jx,px,mQ,mB,mS],['hyp','hyp',sym(),'hyp','hyp'])
const inputAt=(()=>{const [Pp,Qp,Rp]=vars('maskDPower maskDQuot maskDRem');return invoke([Pp,Qp,Rp],[P(2,ix,Pp),Q(n,Pp,Qp),R(Qp,2,Rp)],eq(Rp,d),[mQ,mA,mR],[change(t=>P(2,t,mQ),jx,ix,'hyp','hyp'),'hyp','hyp'])})()
const maskAtEqual=via(mR,apply('scope_bw_mask_right_one',[mR,mS,mT],[assocSmall(mA,mR),maskPowBit1,maskTruth]),inputAt)
const maskPowBit0=apply('scope_bw_power_digit_away',[ix,jx,px,mQ,mB,mS])
const maskAway=apply('scope_bw_mask_right_zero',[mR,mS,mT],[assocSmall(mA,mR),maskPowBit0,maskTruth])
const maskAtArgs=[n,ix,px,z,d,jx,mQ,mA,mB,mZ,mR,mS,mT]
lemma('scope_bw_mask_digit',maskAtArgs,[...maskHs,...maskAtHs],and(imp(eq(jx,ix),eq(mT,d)),imp(neg(eq(jx,ix)),eq(mT,0))),both(intro(maskAtEqual),intro(maskAway)))
const maskRead=(j,p,q,t,a,b,r,s)=>apply('scope_bw_mask_digit',[n,ix,px,z,d,j,p,a,b,q,r,s,t])
const maskAllZero=gen(j,gens([p,q,t],intros(3,readQ(n,p,a,readQ(px,p,b,readR(a,2,r,readR(b,2,y,cases(eq(t,0),eq(j,ix),via(d,mp(eq(j,ix),left(imp(neg(eq(j,ix)),eq(t,0)),maskRead(j,p,q,t,a,b,r,y))),'hyp'),mp(neg(eq(j,ix)),right(imp(eq(j,ix),eq(t,d)),maskRead(j,p,q,t,a,b,r,y)))))))))))
const mEq=(j,p,q,t,u,x,c)=>{const read=maskRead(j,p,q,t,a,x,r,c);return cases(eq(t,c),eq(j,ix),via(d,mp(eq(j,ix),left(imp(neg(eq(j,ix)),eq(t,0)),read)),1,'hyp',sym(apply('scope_bw_power_digit_at',[ix,j,px,p,x,c],['hyp','hyp',sym(),'hyp','hyp']))),via(0,mp(neg(eq(j,ix)),right(imp(eq(j,ix),eq(t,d)),read)),sym(apply('scope_bw_power_digit_away',[ix,j,px,p,x,c]))))}
const maskAllPower=gen(j,gens([p,q,t,u,x,c],intros(6,have(Q(px,p,x),alignQ(px,j,p,u,x),readQ(n,p,a,readR(a,2,r,mEq(j,p,q,t,u,x,c)))))))
const maskFinal=cases(eq(z,mul(d,px)),eq(d,0),via(0,apply('scope_bit_digit_zero_of_all_zero',[z],[maskAllZero]),rw(d,0,'hyp')),have(eq(d,1),remOne(d),via(px,inj(z,px,maskAllPower),rw(d,1,'hyp'))))
lemma('scope_bw_mask_and',[n,ix,px,z,d],[...maskHs,le(d,1)],eq(z,mul(d,px)),maskFinal)
const [zpMask]=vars('maskZprime')
const maskReverse=via(zpMask,apply('scope_bw_comm_exact',[...andT,px,n,z,zpMask],['rfl','hyp','hyp']),apply('scope_bw_mask_and',[n,ix,px,zpMask,d]))
lemma('scope_bw_mask_and_rev',[n,ix,px,z,zpMask,d],[P(2,ix,px),digitGoal(n,ix,d),B(andT,n,px,zpMask),B(andT,px,n,z),le(d,1)],eq(z,mul(d,px)),maskReverse)
const digitAtZero=gen(k,gens([p,q,r],intros(3,apply('remainder_unique',[n,2,r,d],[change(t=>R(t,2,r),q,n,quotientOne0(n,p,q),'hyp'),'hyp']))))
const boddDigit=gens([p,q,r],intros(3,apply('remainder_unique',[n,2,r,d],[change(t=>R(t,2,r),q,n,quotientOne0(n,p,q),'hyp'),'hyp'])))
const boddResult=apply('scope_bw_mask_and_rev',[n,0,1,z,zpMask,d],[use('power_start',2),boddDigit,'hyp','hyp',assocSmall(n,d)])
lemma('scope_bw_bodd_and_one',[n,z,zpMask,d],[R(n,2,d),B(andT,n,1,zpMask),B(andT,1,n,z)],eq(z,d),via(mul(d,1),boddResult,'ring'))
const swapped=[f0,f2,f1,f3],swFs1=ds(table,a,b,r,y,t),swFs2=ds(swapped,b,a,y,r,c)
const swl=via(mul(f1,y),mp(eq(a,0),projection(0,swFs1)),sym(mp(eq(a,0),projection(1,swFs2))))
const swr=via(mul(f2,r),mp(eq(b,0),projection(1,swFs1)),sym(mp(eq(b,0),projection(0,swFs2))))
const swbt=(i,j)=>via(table[i*2+j],mp(eq(y,j),mp(eq(r,i),mp(neg(eq(b,0)),mp(neg(eq(a,0)),projection(2+i*2+j,swFs1))))),sym(mp(eq(r,i),mp(eq(y,j),mp(neg(eq(a,0)),mp(neg(eq(b,0)),projection(2+j*2+i,swFs2)))))))
lemma('scope_bw_swap_digit',[...table,a,b,r,y,t,c],[le(r,1),le(y,1),D(table,a,b,r,y,t),D(swapped,b,a,y,r,c)],eq(t,c),cases(eq(t,c),eq(a,0),swl,cases(eq(t,c),eq(b,0),swr,cCaseR(r,cCaseR(y,swbt(0,0),swbt(0,1)),cCaseR(y,swbt(1,0),swbt(1,1))))))
const swapRead=(n,m,z,w,k,p,q,t,u,x,c)=>apply('scope_bw_swap_digit',[...table,a,b,r,y,t,c],[assocSmall(a,r),assocSmall(b,y),at(table,n,m,z,k,p,a,b,q,r,y,t),at(swapped,m,n,w,k,p,b,a,x,y,r,c,'hyp',['hyp','hyp','hyp',alignQ(w,k,p,u,x)])])
const swapDigits=gen(k,gens([p,q,t,u,x,c],intros(6,readQ(n,p,a,readQ(m,p,b,readR(a,2,r,readR(b,2,y,swapRead(n,m,z,w,k,p,q,t,u,x,c))))))))
lemma('scope_bw_swap_pointwise',[...table,n,m,z,w],[B(table,n,m,z),B(swapped,m,n,w)],eq(z,w),inj(z,w,swapDigits))
export const helpers=[...prior,...[...entries].filter(([id])=>id.startsWith('scope_bw_')).map(([id,r])=>[id,r.formula,r.script])]
