import '../tools/proofs.mjs'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,pack,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,rw,congr,lemma,apply,use,have,spec,invoke,induct,absurd,cases,gap} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelMulLt,posSucc,posMul} from '../tools/order.mjs'
import {factorial as F,choose as C,quotient as Q,division as Div} from '../tools/graphs.mjs'
import {readFact,sameFact} from '../tools/recursion.mjs'
import {readQ} from '../tools/log-division.mjs'
import {sameChoose,chooseProd} from '../tools/choose.mjs'
import {factDvd} from '../tools/fact-order.mjs'
import {factPos,factNz,nextFact} from '../tools/fact.mjs'
import {divides as dvd} from '../tools/sequence.mjs'
import {factor} from '../tools/divisibility.mjs'
import {mulCancel} from '../tools/mod-cancel.mjs'
const [n,i,k,vb,c,e,f,g,q,h,Fb,Gb,Qb,Hb,e0,r,a,b,z,w]=vars('n i k coefficient c e factorial denom quotient choose f2 g2 q2 h2 e0 gap a b z w')
export const Coeff=(n,i,z)=>{const [f,g,q,h]=vars('numFact denFact quotient choose');return exists([f,g,q,h],conj(F(n,f),F(s(i),g),Q(f,g,q),C(s(n),i,h),eq(z,mul(q,h))))}
const cfFields=(n,i,z,f,g,q,h)=>[F(n,f),F(s(i),g),Q(f,g,q),C(s(n),i,h),eq(z,mul(q,h))]
const cofs=cfFields(n,i,c,f,g,q,h),cofs2=cfFields(n,i,e,Fb,Gb,Qb,Hb)
lemma('bernoulli_coeff_total',[n,i],[],ex(c,Coeff(n,i,c)),
 readFact(n,f,readFact(s(i),g,readQ(f,g,q,
 obtain(h,C(s(n),i,h),use('choose_total',s(n),i),witness(mul(q,h),witnesses([f,g,q,h],pack('hyp','hyp','hyp','hyp','rfl'))))))))
const eqQ=apply('quotient_unique',[f,g,q,Qb],['hyp',change(t=>Q(f,t,Qb),Gb,g,sym(sameFact(s(i),g,Gb)),change(t=>Q(t,Gb,Qb),Fb,f,sym(sameFact(n,f,Fb)),'hyp'))])
const eqH=sameChoose(s(n),i,h,Hb)
const eqCoeff=via(mul(q,h),'hyp',mul(Qb,Hb),rw(q,Qb,eqQ,rw(h,Hb,eqH,'ring')),sym())
lemma('bernoulli_coeff_unique',[n,i,c,e],[Coeff(n,i,c),Coeff(n,i,e)],eq(c,e),
 obtainAll([f,g,q,h],conj(...cofs),'hyp',unpack(cofs,'hyp',obtainAll([Fb,Gb,Qb,Hb],conj(...cofs2),'hyp',unpack(cofs2,'hyp',eqCoeff)))))
const exactDiv=apply('division_quotient',[f,g,q,0],[both(factPos(s(i),g),via(add(mul(g,q),0),'ring','hyp'))])
const exactQ=apply('quotient_unique',[f,g,q,Qb],['hyp',exactDiv]) // not used
const qEx=apply('quotient_unique',[f,g,q,Qb],['hyp',apply('division_quotient',[f,g,Qb,0],[both(factPos(s(i),g),via(mul(g,Qb),'ring','hyp'))])])
const qEq=via(mul(g,Qb),'hyp','ring')
lemma('bernoulli_quotient_factorial_exact',[n,i,f,g,q],[lt(i,n),F(n,f),F(s(i),g),Q(f,g,q)],eq(mul(g,q),f),
 factor(g,f,Qb,via(mul(g,Qb),rw(q,Qb,qEx,'ring'),'hyp'),factDvd(s(i),n,g,f,'hyp','hyp','hyp')))
lemma('bernoulli_coeff_factorial_scale',[n,i,c,f,g,h],[lt(i,n),F(n,f),F(s(i),g),C(s(n),i,h),Coeff(n,i,c)],eq(mul(c,g),mul(f,h)),
 obtainAll([Fb,Gb,Qb,Hb],conj(...cfFields(n,i,c,Fb,Gb,Qb,Hb)),'hyp',
 unpack(cfFields(n,i,c,Fb,Gb,Qb,Hb),'hyp',
 have(eq(f,Fb),sameFact(n,f,Fb),have(eq(g,Gb),sameFact(s(i),g,Gb),have(eq(h,Hb),sameChoose(s(n),i,h,Hb),
 have(eq(mul(Gb,Qb),Fb),apply('bernoulli_quotient_factorial_exact',[n,i,Fb,Gb,Qb]),
 via(mul(mul(Qb,Hb),Gb),rw(c,mul(Qb,Hb),'hyp',rw(g,Gb,'hyp','ring')),mul(mul(Gb,Qb),Hb),'ring',mul(Fb,Hb),rw(mul(Gb,Qb),Fb,'hyp','ring'),rw(f,Fb,'hyp',rw(h,Hb,'hyp','ring'))))))))))
import {stepFact} from '../tools/fact.mjs'
const eqGap=eq(add(i,r),n)
const eqGapS=via(s(add(i,r)),'ring',s(n),congr(z,s(z),add(i,r),n),'rfl')
const fPart=chooseProd(n,i,a,r,f,g,h,'hyp','hyp','hyp','hyp','hyp')
const succPart=chooseProd(s(n),i,b,s(r),mul(s(n),f),g,mul(s(r),h),'hyp',eqGapS,stepFact(n,f),'hyp',stepFact(r,h))
const mulEq=via(mul(mul(g,mul(s(r),h)),b),'ring',mul(s(n),f),succPart,mul(s(n),mul(mul(g,h),a)),rw(f,mul(mul(g,h),a),sym(fPart),'ring'),'ring')
lemma('bernoulli_choose_adjacent',[n,i,r,a,b],[eqGap,C(n,i,a),C(s(n),i,b)],eq(mul(s(r),b),mul(s(n),a)),
 readFact(n,f,readFact(i,g,readFact(r,h,mulCancel(mul(s(r),b),mul(s(n),a),mul(g,h),mulEq,
 intro(mp(eq(0,mul(g,h)),ne(0,mul(g,h),posMul(g,h,factPos(i,g),factPos(r,h))),sym())))))))
const readyFields=[eq(add(i,r),n),F(n,f),F(s(i),g),C(n,i,a),C(s(n),i,b),Coeff(n,i,c),eq(mul(c,g),mul(f,b)),eq(mul(s(r),b),mul(s(n),a))]
lemma('bernoulli_coeff_ready',[n,i],[lt(i,n)],exists([r,f,g,a,b,c],conj(...readyFields)),
 gap(r,i,n,readFact(n,f,readFact(s(i),g,obtain(a,C(n,i,a),use('choose_total',n,i),
 obtain(b,C(s(n),i,b),use('choose_total',s(n),i),obtain(c,Coeff(n,i,c),apply('bernoulli_coeff_total',[n,i]),
 witnesses([r,f,g,a,b,c],pack('hyp','hyp','hyp','hyp','hyp','hyp',apply('bernoulli_coeff_factorial_scale',[n,i,c,f,g,b]),apply('bernoulli_choose_adjacent',[n,i,r,a,b])))))))),weaken(i,n,'hyp')))
