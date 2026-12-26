// Extract only the independently verified scalar factorization extensionality proof, no unused Kummer helpers.
import {factorization as Fac,facAt} from '../nat-factorization-range-product-exact/factorization-helpers.mjs'
import {vars,add,mul,s,eq,lt,le,neg,and,conj,imp,impl,all,every,exists,gen,gens,intro,intros,unpack,obtain,obtainAll,via,sym,rw,lemma,apply,use,have,invoke,spec,induct,request,mp,both,cases,absurd,congr} from '../../tools/calculus.mjs'
import {entry as E,prime as Pr,divides as dvd} from '../../tools/sequence.mjs'
import {power as P,choose as Choose} from '../../tools/graphs.mjs'
import {readEntry,sameEntry} from '../../tools/entry.mjs'
import {readPower,samePower} from '../../tools/recursion.mjs'
import {peelPower,zeroPower,setPower} from '../../tools/power.mjs'
import {withPrime,strongInduction} from '../../tools/prime-divisors.mjs'
import {bound,nonzero,primeNz} from '../../tools/prime.mjs'
import {choosePos} from '../../tools/choose.mjs'
import {forward,iff,addCan,factor,pos} from '../../tools/divisibility.mjs'
import {refl,weaken,notLe,notLt,strict,ltLe,change,eqLE,unsucc,zero,conflict,ne,convert,timesLt,posMul,posSucc,fromEq} from '../../tools/order.mjs'
import {prover,saveResult} from '../../tools/prover.mjs'
import {here} from '../../tools/environment.mjs'
const [a,b,p,q,n,l,i,j,c,x,y,z,ea,eb,ep,fx,fy,fz,u,v,w,r,e,f,g,A,B,qa,qb,code,stride,ov,oe,op,stepE,stepPower,stepOld]=vars('a b p q n l i j out x y z expA expB expP fX fY fZ u v w r e f g A B qa qb code stride oldVal oldExp oldPower stepExp stepPower stepOld')
const sameVals=(a,b)=>{const [r,e,f]=vars('p e f');return every([r,e,f],impl(Pr(r),Fac(a,r,e),Fac(b,r,f),eq(e,f)))}
const equalVal=(a,b,p,ea,eb)=>{const [rr,ee,ff]=vars('freshR freshE freshF');return invoke([rr,ee,ff],[Pr(rr),Fac(a,rr,ee),Fac(b,rr,ff)],eq(ee,ff),[p,ea,eb])}
const getFac=(n,p,e,body)=>obtain(e,Fac(n,p,e),use('scope_factorization_total',n,p),body)
const valOne=(p,e)=>invoke([u],[Fac(1,p,u)],eq(u,0),[e],[],use('scope_factorization_one',p))
const valPos=(n,p,e)=>invoke([u],[Fac(n,p,u)],lt(0,u),[e],[],apply('scope_factorization_pos_of_dvd',[n,p]))
const valMul=(a,b,p,prod,ea,eb,ha,hb,prodH='hyp')=>invoke([u,v,w],[Fac(mul(a,b),p,u),Fac(a,p,v),Fac(b,p,w)],eq(u,add(v,w)),[prod,ea,eb],[prodH,'hyp','hyp'],apply('scope_factorization_mul_nonzero',[p,a,b],[ha,hb]))
const divOfValPos=(n,p,e,proof)=>apply('scope_factorization_dvd_of_pos',[n,p],[gen(f,intro(change(z=>lt(0,z),e,f,apply('scope_factorization_unique',[n,p,e,f]),proof)))])
const qNz=(p,x,a)=>intro(mp(eq(a,0),'hyp',via(mul(p,x),sym(),rw(x,0,'hyp'))))
const prop=a=>{const b=vars('targetNat')[0];return all(b,impl(neg(eq(a,0)),neg(eq(b,0)),sameVals(a,b),eq(a,b)))}
const extStep=(a,ih)=>{
 const oneA=invoke([u],[Fac(1,p,u)],eq(u,0),[ea],[change(z=>Fac(z,p,ea),a,1,'hyp','hyp')],use('scope_factorization_one',p))
 const badB=getFac(a,p,ea,getFac(b,p,eb,mp(eq(0,eb),ne(0,eb,valPos(b,p,eb)),via(ea,sym(oneA),equalVal(a,b,p,ea,eb)))))
 const bOne=['dne',intro(withPrime(b,p,badB))]
 const base=via(1,'hyp',sym(bOne))
 const dvdB=getFac(a,p,ea,getFac(b,p,eb,divOfValPos(b,p,eb,change(z=>lt(0,z),ea,eb,equalVal(a,b,p,ea,eb),valPos(a,p,ea)))))
 const primeFacA=change(z=>Fac(z,r,A),a,mul(p,qa),sym(),'hyp')
 const primeFacB=change(z=>Fac(z,r,B),b,mul(p,qb),sym(),'hyp')
 const valA=valMul(p,qa,r,A,ep,e,primeNz(p),qNz(p,qa,a),primeFacA)
 const valB=valMul(p,qb,r,B,ep,f,primeNz(p),qNz(p,qb,b),primeFacB)
 const eqParts=addCan(e,f,ep,via(A,sym(valA),B,equalVal(a,b,r,A,B),valB))
 const subVals=gens([r,e,f],intros(3,getFac(p,r,ep,getFac(a,r,A,getFac(b,r,B,eqParts)))))
 const smaller=convert(s(qa),a,s(mul(1,qa)),mul(p,qa),timesLt(1,p,qa,qa,bound(p),pos(qa,qNz(p,qa,a)),refl(qa)),'ring','hyp')
 const subEq=invoke([u],[neg(eq(qa,0)),neg(eq(u,0)),sameVals(qa,u)],eq(qa,u),[qb],[qNz(p,qa,a),qNz(p,qb,b),subVals],ih(qa,smaller))
 const combine=via(mul(p,qa),sym(),mul(p,qb),congr(z,mul(p,z),qa,qb,subEq),'hyp')
 const step=withPrime(a,p,have(dvd(p,b),dvdB,factor(p,a,qa,factor(p,b,qb,combine))))
 return gen(b,intros(3,cases(eq(a,b),eq(a,1),base,step)))
}
lemma('scope_factorization_scalar_ext_direct',[],[],all(a,prop(a)),strongInduction(prop,extStep))


