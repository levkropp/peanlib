import './sigma-parity.mjs'
import {Sum,OddSum,Sigma,OddSigma,POrd,POdd,ordR,oddR,stepYes,stepNo,formula,finish} from './sigma-traces.mjs'
import {vars,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,gen,gens,intro,intros,unpack,obtain,obtainAll,via,sym,rw,lemma,apply,use,have,invoke,spec,induct,mp,both,left,right,cases,absurd,congr,witness,witnesses,pack} from '../../tools/calculus.mjs'
import {prime as Pr,divides as dvd} from '../../tools/sequence.mjs'
import {power as P,even as Ev,odd as Od} from '../../tools/graphs.mjs'
import {refl,zero,fromEq,trans,plus,times,timesLt,convert,change,ltLe,weaken,posSucc,notLt,notLe,strict,unsucc,eqLE,conflict,leLt,succLe,ne,posMul} from '../../tools/order.mjs'
import {pos,addCan} from '../../tools/divisibility.mjs'
import {nonzero} from '../../tools/prime.mjs'
import {strongInduction} from '../../tools/prime-divisors.mjs'
import {readPower,samePower} from '../../tools/recursion.mjs'
import {stepPower,zeroPower,setPower} from '../../tools/power.mjs'
import {powPos} from '../../tools/fact.mjs'
import {odd,fromNoOdd,noEven} from '../../tools/odd.mjs'
const [n,m,k,p,q,r,v,w,z,x,y,a,b,c,h,l,p0,s0,o0,t]=vars('number oddFactor exp power residue tmp baseSigma sigmaOut oddOut x y a b c h length previousPower previousSum previousOdd replace')
export const Decomp=n=>{const [k,p,m]=vars('powerExp power oddPart');return exists([k,p,m],conj(P(2,k,p),Od(m),eq(n,mul(p,m))))}
const facProp=n=>imp(neg(eq(n,0)),Decomp(n))
const twoPowPos=(k,p)=>powPos(2,k,p,posSucc(1))
const stepDecomp=(n,ih)=>{
 const [a,j,q,m]=vars('half exponent power oddFactor')
 const oddCase=witnesses([0,1,n],pack(use('power_start',2),'hyp',sym(use('one_mul',n))))
 const aNz=intro(mp(eq(n,0),'hyp',via(add(a,a),'hyp',rw(a,0,'hyp'))))
 const aLt=convert(s(a),n,add(a,1),add(a,a),plus(a,a,1,a,refl(a),pos(a,aNz)),'ring',sym())
 const smaller=mp(neg(eq(a,0)),ih(a,aLt),aNz)
 const join=via(add(a,a),'hyp',mul(2,a),'ring',mul(2,mul(q,m)),congr(t,mul(2,t),a,mul(q,m)), 'ring')
 const factor=obtainAll([j,q,m],conj(P(2,j,q),Od(m),eq(a,mul(q,m))),smaller,
  unpack([P(2,j,q),Od(m),eq(a,mul(q,m))],'hyp',witnesses([s(j),mul(q,2),m],pack(stepPower(2,j,q),'hyp',join))))
 const evenCase=obtain(a,eq(n,add(a,a)),fromNoOdd(n),factor)
 return intro(cases(Decomp(n),Od(n),oddCase,evenCase))
}
lemma('scope_euler_factor_two_odd',[],[],all(n,facProp(n)),strongInduction(facProp,stepDecomp))
export const readDecomp=(n,k,p,m,body,nz='hyp')=>{const [q]=vars('number');return obtainAll([k,p,m],conj(P(2,k,p),Od(m),eq(n,mul(p,m))),mp(neg(eq(n,0)),spec(q,facProp(q),n,use('scope_euler_factor_two_odd')),nz),unpack([P(2,k,p),Od(m),eq(n,mul(p,m))],'hyp',body))}
const readSigma=(n,x,body)=>obtain(x,Sigma(n,x),use('scope_euler_sigma_total',n,n),body)
const readOddSigma=(n,x,body)=>obtain(x,OddSigma(n,x),use('scope_euler_odd_sigma_total',n,n),body)
const oddMNonzero=intro(mp(Od(0),use('nat_not_odd_zero'),change(t=>Od(t),m,0,'hyp','hyp')))
const oddEq=apply('scope_euler_sum_odd_number',[m,m,v,z])
const oddBase=readOddSigma(m,z,change(t=>OddSigma(m,t),z,v,sym(oddEq),'hyp'))
lemma('scope_euler_odd_number_sigma_graph',[m,v],[Od(m),Sigma(m,v)],OddSigma(m,v),oddBase)
// Actual PA graph law σ(2^k*m)+σ(m)=2·2^k·σ(m) and preservation
// of the odd sum. The induction only uses the independently derived
// weighted divisor-pair doubling theorem, not generic sigma multiplicativity.
const prop=k=>{const [p,w]=vars('power sigma');return every([p,w],impl(P(2,k,p),Sigma(mul(p,m),w),and(eq(add(w,v),mul(mul(2,p),v)),OddSigma(mul(p,m),v))))}
const pOne=zeroPower(2,p)
const pOneEq=via(mul(1,m),congr(t,mul(t,m),p,1,pOne),use('one_mul',m))
const sigmaEq=apply('scope_euler_sigma_unique',[m,m,w,v],[change(t=>Sigma(t,w),mul(p,m),m,pOneEq,'hyp'),'hyp'])
const baseEq=via(add(v,v),congr(t,add(t,v),w,v,sigmaEq),mul(2,v),'ring',mul(mul(2,1),v),'ring',congr(t,mul(mul(2,t),v),1,p,sym(pOne)))
const baseOdd=change(t=>OddSigma(t,v),m,mul(p,m),sym(pOneEq),apply('scope_euler_odd_number_sigma_graph',[m,v]))
const base=gens([p,w],intros(2,both(baseEq,baseOdd)))
const pSame=samePower(2,s(k),p,mul(p0,2),'hyp',stepPower(2,k,p0))
const n0=mul(p0,m),n2=mul(2,n0)
const decomp=via(mul(mul(p0,2),m),congr(t,mul(t,m),p,mul(p0,2),pSame),'ring')
const n0Nz=nonzero(n0,posMul(p0,m,twoPowPos(k,p0),pos(m,oddMNonzero)))
const ih=invoke([q,r],[P(2,k,q),Sigma(mul(q,m),r)],and(eq(add(r,v),mul(mul(2,q),v)),OddSigma(mul(q,m),v)),[p0,s0])
const newSigma=change(t=>Sigma(t,w),mul(p,m),n2,decomp,'hyp')
const sigmaDouble=apply('scope_euler_sigma_double',[n0,w,s0,v],[n0Nz,newSigma,'hyp','hyp'])
const sumEq=via(add(add(mul(2,s0),v),v),congr(t,add(t,v),w,add(mul(2,s0),v),sigmaDouble),
 mul(2,add(s0,v)),'ring',mul(2,mul(mul(2,p0),v)),congr(t,mul(2,t),add(s0,v),mul(mul(2,p0),v)),
 mul(mul(2,mul(p0,2)),v),'ring',congr(t,mul(mul(2,t),v),mul(p0,2),p,sym(pSame)))
const oddEqNew=apply('scope_euler_odd_sigma_double',[n0,v,o0],[n0Nz,'hyp','hyp'])
const oddNew=readOddSigma(n2,o0,change(t=>OddSigma(t,v),n2,mul(p,m),sym(decomp),change(t=>OddSigma(n2,t),o0,v,oddEqNew,'hyp')))
const next=readPower(2,k,p0,readSigma(n0,s0,unpack([eq(add(s0,v),mul(mul(2,p0),v)),OddSigma(n0,v)],ih,both(sumEq,oddNew))))
lemma('scope_euler_two_power_sigma',[m,v],[Od(m),Sigma(m,v)],all(k,prop(k)),induct(k,base,gens([p,w],intros(2,next))))
// Exact full σ(1)=1, then pure powers of two as an immediate PA instance.
const step1=both(intro('ring'),intro(absurd(mp(dvd(1,1),'hyp',use('one_divides',1)))))
const sigma1=apply('scope_euler_sigma_step',[1,0,0,1],[use('scope_euler_sigma_start',1),step1])
lemma('scope_euler_sigma_one',[],[],Sigma(1,1),sigma1)
// Instantiate all(k,prop) explicitly.
// Build without the invalid sketch above: use a fresh exponent binder.
const [j]=vars('pureExponent')
const purePrem=every([q,r],impl(P(2,j,q),Sigma(mul(q,1),r),and(eq(add(r,1),mul(mul(2,q),1)),OddSigma(mul(q,1),1))))
const pureProof=invoke([q,r],[P(2,k,q),Sigma(mul(q,1),r)],and(eq(add(r,1),mul(mul(2,q),1)),OddSigma(mul(q,1),1)),[p,w],['hyp',change(t=>Sigma(t,w),p,mul(p,1),sym(use('mul_one',p)),'hyp')],spec(j,purePrem,k,apply('scope_euler_two_power_sigma',[1,1],[witness(0,'ring'),sigma1])))
lemma('scope_euler_pure_two_sigma',[k,p,w],[P(2,k,p),Sigma(p,w)],eq(s(w),mul(2,p)),via(add(w,1),'ring',mul(mul(2,p),1),left(OddSigma(mul(p,1),1),pureProof),use('mul_one',mul(2,p))))
const ids=['scope_euler_factor_two_odd','scope_euler_two_power_sigma','scope_euler_pure_two_sigma']
lemma('scope_euler_power_sigma_bundle',[],[],conj(...ids.map(formula)),pack(...ids.map(id=>use(id))))
if(!process.env.EULER_POWER_LIB)await finish(process.argv[2]??'scope_euler_power_sigma_bundle','.work/euclid-euler')
