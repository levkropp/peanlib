import './sigma-two-power.mjs'
import './sigma-proper.mjs'
import {Sigma,Sum,OddSigma,formula,finish} from './sigma-traces.mjs'
import {readDecomp} from './sigma-two-power.mjs'
import {vars,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,gen,gens,intro,intros,unpack,obtain,obtainAll,via,sym,rw,lemma,apply,use,have,invoke,spec,induct,mp,both,left,right,cases,absurd,congr,witness,witnesses,pack} from '../../tools/calculus.mjs'
import {prime as Pr,divides as dvd,either} from '../../tools/sequence.mjs'
import {power as P,even as Ev,odd as Od} from '../../tools/graphs.mjs'
import {refl,zero,fromEq,trans,plus,times,timesLt,convert,change,ltLe,weaken,posSucc,notLt,notLe,strict,unsucc,eqLE,conflict,leLt,succLe,ne,posPred,posMul} from '../../tools/order.mjs'
import {pos,addCan,factor,iff,forward,reverse} from '../../tools/divisibility.mjs'
import {nonzero,bound} from '../../tools/prime.mjs'
import {readPower,samePower} from '../../tools/recursion.mjs'
import {stepPower,zeroPower,setPower,onePower,monoPow} from '../../tools/power.mjs'
import {powPos} from '../../tools/fact.mjs'
import {odd,noEven} from '../../tools/odd.mjs'
import {mulCancel} from '../../tools/mod-cancel.mjs'
const [n,k,p,m,M,v,j,l,r,h,x,y,z,t,a,b,w,q]=vars('n exponent power oddPart mersenne sigma factor length proper half x y z replacement a b w previousPower')
export const Perfect=n=>and(neg(eq(n,0)),Sigma(n,mul(2,n)))
export const FormEuler=n=>{const [k,p,m]=vars('exp p mersenne');return exists([k,p,m],conj(P(2,k,p),Pr(m),eq(s(m),mul(2,p)),eq(n,mul(p,m))))}
const posP=powPos(2,k,p,posSucc(1))
const nzP=nonzero(p,posP)
const mNz=intro(mp(Od(0),use('nat_not_odd_zero'),change(t=>Od(t),m,0,'hyp','hyp')))
const mPos=pos(m,mNz)
// If the original number is even, the extracted exponent cannot be zero.
const pIfZero=zeroPower(2,p,setPower(2,k,0,p,'hyp'))
const nEqM=via(mul(p,m),'hyp',mul(1,m),congr(t,mul(t,m),p,1,pIfZero),use('one_mul',m))
const exponentNz=intro(mp(Ev(m),noEven(m,'hyp'),change(t=>Ev(t),n,m,nEqM,'hyp')))
lemma('scope_euler_even_decomp_exp_nonzero',[n,k,p,m],[Ev(n),P(2,k,p),Od(m),eq(n,mul(p,m))],neg(eq(k,0)),exponentNz)
const kNz=apply('scope_euler_even_decomp_exp_nonzero',[n,k,p,m])
const pGe2=monoPow(2,1,k,2,p,posSucc(1),pos(k,kNz),onePower(2),'hyp')
const Mge3=unsucc(3,M,change(t=>le(4,t),mul(2,p),s(M),sym(),convert(4,mul(2,p),mul(2,2),mul(2,p),times(2,2,2,p,refl(2),pGe2))))
const Mpos=trans(1,3,M,witness(2,'ring'),Mge3)
const Mnz=nonzero(M,Mpos)
const Mgt1=trans(2,3,M,use('le_succ',2),Mge3)
// PA power-sum graph on n=p*m.
const sigmaOfProd=change(t=>Sigma(t,mul(2,n)),n,mul(p,m),'hyp','hyp')
const powProp=(k)=>{const [p,w]=vars('power total');return every([p,w],impl(P(2,k,p),Sigma(mul(p,m),w),and(eq(add(w,v),mul(mul(2,p),v)),OddSigma(mul(p,m),v))))}
const sumLaw=left(OddSigma(mul(p,m),v),invoke([x,y],[P(2,k,x),Sigma(mul(x,m),y)],and(eq(add(y,v),mul(mul(2,x),v)),OddSigma(mul(x,m),v)),[p,mul(2,n)],['hyp',sigmaOfProd],spec(h,powProp(h),k,apply('scope_euler_two_power_sigma',[m,v]))))
// Cancel the shared summand v from (2*n)+v=(M+1)*v.
const MVeq=addCan(mul(2,n),mul(M,v),v,via(add(mul(2,n),v),'ring',mul(mul(2,p),v),sumLaw,mul(s(M),v),congr(t,mul(t,v),mul(2,p),s(M),sym()),'ring'))
// Direct divisibility of m, with no unproved coprimality factor step.
const MVeqSum=via(mul(2,n),sym(MVeq),mul(2,mul(p,m)),congr(t,mul(2,t),n,mul(p,m)),
 mul(mul(2,p),m),'ring',mul(s(M),m),congr(t,mul(t,m),mul(2,p),s(M),sym()),'ring')
const MdvdM=apply('dvd_remove_left',[M,mul(M,m),m],[witness(m,'rfl'),witness(v,MVeqSum)])
// Extract m=M*j, cancel M, and identify σ(m)=m+j.
const jNz=intro(mp(eq(m,0),mNz,via(mul(M,j),sym(),rw(j,0,'hyp'))))
const jPos=pos(j,jNz)
const MleM=convert(M,m,mul(M,1),mul(M,j),times(M,M,1,j,refl(M),jPos),'ring','hyp')
const mGt1=trans(2,M,m,Mgt1,MleM)
const sigmaEq=mulCancel(v,add(m,j),M,via(mul(M,v),'ring',add(mul(M,m),m),MVeqSum,
 add(mul(M,m),mul(M,j)),congr(t,add(mul(M,m),t),m,mul(M,j),sym()),'ring'),Mnz)
const sigmaProper=apply('scope_euler_sigma_add_self',[m,l,r,v])
const jeq=addCan(j,r,m,via(v,sym(sigmaEq),add(r,m),sigmaProper,'ring'))
const rdvd=change(t=>dvd(t,m),j,r,jeq,witness(M,via(mul(M,j),'ring','hyp')))
const dichotomy=apply('scope_euler_proper_sum_dvd',[m,l,r],[mGt1,'hyp','hyp',rdvd])
const jEqR=jeq
const rEqM=mp(neg(eq(r,1)),dichotomy)
const jEqM=via(r,jEqR,rEqM)
const impossible=mp(lt(m,m),use('lt_irrefl',m),convert(s(m),m,s(mul(1,m)),mul(M,m),timesLt(1,M,m,m,Mgt1,mPos,refl(m)),'ring',via(mul(M,j),congr(t,mul(M,t),m,j,sym(jEqM)),'hyp')))
const rOne=['dne',intro(impossible)]
const jOne=via(r,jEqR,'hyp')
const mEqM=via(mul(M,j),sym(),mul(M,1),congr(t,mul(M,t),j,1,jOne),use('mul_one',M))
const primeM=apply('scope_euler_proper_sum_one_prime',[m,l,r],[mGt1,'hyp','hyp','hyp'])
const primeMersenne=change(t=>Pr(t),m,M,mEqM,primeM)
const result=have(eq(r,1),rOne,witnesses([k,p,M],pack('hyp',primeMersenne,'hyp',via(mul(p,m),'hyp',congr(t,mul(p,t),m,M,mEqM)))))
const proper=obtain(l,eq(m,s(l)),posPred(m,mPos),obtain(r,Sum(m,l,r),use('scope_euler_sigma_total',m,l),result))
const factorProof=factor(M,m,j,proper,MdvdM)
const eulerForward=readDecomp(n,k,p,m,obtain(M,eq(mul(2,p),s(M)),posPred(mul(2,p),posMul(2,p,posSucc(1),posP)),have(eq(s(M),mul(2,p)),sym(),obtain(v,Sigma(m,v),use('scope_euler_sigma_total',m,m),factorProof))))
lemma('scope_euler_even_perfect_to_mersenne',[n],[Ev(n),neg(eq(n,0)),Sigma(n,mul(2,n))],FormEuler(n),eulerForward)
// Prime Mersenne implies positive exponent and odd M.
const expNz=intro(conflict(1,M,bound(M),unsucc(M,1,fromEq(s(M),2,via(mul(2,p),'hyp',mul(2,1),congr(t,mul(2,t),p,1,pIfZero),'ring')))))
lemma('scope_euler_mersenne_prime_exp_nonzero',[k,p,M],[P(2,k,p),Pr(M),eq(s(M),mul(2,p))],neg(eq(k,0)),expNz)
const evenSucc=witness(p,via(mul(2,p),'hyp','ring'))
const oddSucc=witness(h,via(s(add(h,h)),congr(t,s(t),M,add(h,h)),'ring'))
const mersenneOdd=odd(M,intro(obtain(h,eq(M,add(h,h)),'hyp',mp(Ev(s(M)),noEven(s(M),oddSucc),evenSucc))))
lemma('scope_euler_mersenne_odd',[p,M],[eq(s(M),mul(2,p))],Od(M),mersenneOdd)
const nzK=apply('scope_euler_mersenne_prime_exp_nonzero',[k,p,M])
const nEven=obtain(h,eq(k,s(h)),posPred(k,pos(k,nzK)),readPower(2,h,q,have(eq(p,mul(q,2)),samePower(2,s(h),p,mul(q,2),setPower(2,k,s(h),p,'hyp'),stepPower(2,h,q)),witness(mul(q,M),via(mul(mul(q,2),M),congr(t,mul(t,M),p,mul(q,2)),'ring')))))
lemma('scope_euler_mersenne_product_even',[k,p,M],[P(2,k,p),Pr(M),eq(s(M),mul(2,p))],Ev(mul(p,M)),nEven)
const MprimeNz=nonzero(M,trans(1,2,M,posSucc(1),bound(M)))
const nNz=nonzero(mul(p,M),posMul(p,M,posP,pos(M,MprimeNz)))
const primeSigma=obtain(v,Sigma(M,v),use('scope_euler_sigma_total',M,M),change(t=>Sigma(M,t),v,s(M),via(add(1,M),apply('scope_euler_sigma_prime',[M,v]),'ring'),'hyp'))
const Msum=s(M),targetSum=mul(2,mul(p,M))
const oddM=apply('scope_euler_mersenne_odd',[p,M])
const powPropM=(k)=>{const [p,w]=vars('power total');return every([p,w],impl(P(2,k,p),Sigma(mul(p,M),w),and(eq(add(w,Msum),mul(mul(2,p),Msum)),OddSigma(mul(p,M),Msum))))}
const mulSum=left(OddSigma(mul(p,M),Msum),invoke([x,y],[P(2,k,x),Sigma(mul(x,M),y)],and(eq(add(y,Msum),mul(mul(2,x),Msum)),OddSigma(mul(x,M),Msum)),[p,w],['hyp','hyp'],spec(h,powPropM(h),k,apply('scope_euler_two_power_sigma',[M,Msum],[oddM,primeSigma]))))
const valueEq=addCan(w,targetSum,Msum,via(add(w,Msum),'ring',mul(mul(2,p),Msum),mulSum,
 add(mul(mul(2,p),M),mul(2,p)),'ring',
 add(mul(mul(2,p),M),Msum),congr(t,add(mul(mul(2,p),M),t),mul(2,p),Msum,sym()),'ring'))
const perfectGraph=obtain(w,Sigma(mul(p,M),w),use('scope_euler_sigma_total',mul(p,M),mul(p,M)),change(t=>Sigma(mul(p,M),t),w,targetSum,valueEq,'hyp'))
lemma('scope_euler_mersenne_product_perfect',[k,p,M],[P(2,k,p),Pr(M),eq(s(M),mul(2,p))],Perfect(mul(p,M)),both(nNz,perfectGraph))
const forwardWhole=intro(unpack([Ev(n),neg(eq(n,0)),Sigma(n,mul(2,n))],'hyp',apply('scope_euler_even_perfect_to_mersenne',[n])))
const reverseWhole=intro(obtainAll([k,p,M],conj(P(2,k,p),Pr(M),eq(s(M),mul(2,p)),eq(n,mul(p,M))),'hyp',
 unpack([P(2,k,p),Pr(M),eq(s(M),mul(2,p)),eq(n,mul(p,M))],'hyp',change(t=>and(Ev(t),Perfect(t)),mul(p,M),n,sym(),both(apply('scope_euler_mersenne_product_even',[k,p,M]),apply('scope_euler_mersenne_product_perfect',[k,p,M]))))))
lemma('scope_euclid_euler_even_perfect_iff',[n],[],iff(and(Ev(n),Perfect(n)),FormEuler(n)),both(forwardWhole,reverseWhole))
if(!process.env.EULER_FINAL_LIB)await finish(process.argv[2]??'scope_euclid_euler_even_perfect_iff','.work/euclid-euler')
