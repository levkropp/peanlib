import './kummer-graph-helpers.mjs'
import {factorization as Fac,facAt} from './factorization-helpers.mjs'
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
// The valuation of a prime power at a distinct prime is zero. This proof
// establishes the stronger un-divisibility for any base not divisible by p.
const notPowProp=e=>all(x,imp(P(q,e,x),neg(dvd(p,x))))
const powBase=gen(x,intro(intro(mp(dvd(p,1),apply('nat_prime_not_dvd_one',[p]),change(z=>dvd(p,z),x,1,zeroPower(q,x),'hyp')))))
const powStep=gen(x,intro(peelPower(q,e,x,y,intro(mp(dvd(p,mul(y,q)),apply('nat_prime_not_dvd_mul',[p,y,q],['hyp',invoke([z],[P(q,e,z)],neg(dvd(p,z)),[y]),'hyp']),change(z=>dvd(p,z),x,mul(y,q),'hyp','hyp'))))))
lemma('scope_prime_not_dvd_power_other',[p,q],[Pr(p),neg(dvd(p,q))],all(e,notPowProp(e)),induct(e,powBase,powStep))
const posPow=(n,p,e,x)=>invoke([u,v],[Fac(n,p,u),P(p,u,v)],lt(0,v),[e,x],[],use('scope_factorization_power_pos',n,p))
const distinctNo=intro(mp(eq(r,i),'hyp',forward(dvd(r,i),eq(r,i),apply('nat_prime_dvd_prime_iff_eq',[r,i]))))
const powOtherNo=invoke([u,v],[P(i,u,v)],neg(dvd(r,v)),[stepE,stepPower],['hyp'],apply('scope_prime_not_dvd_power_other',[r,i],['hyp',distinctNo]))
const zeroOther=invoke([u],[Fac(stepPower,r,u)],eq(u,0),[f],[],apply('scope_factorization_eq_zero_of_not_dvd',[stepPower,r],[powOtherNo]))
const expNonPrime=invoke([u],[Fac(n,i,u)],eq(u,0),[stepE],[],apply('scope_factorization_nonprime',[n,i]))
const powOne=zeroPower(i,stepPower,setPower(i,stepE,0,stepPower,expNonPrime))
const zeroNotPrime=invoke([u],[Fac(1,r,u)],eq(u,0),[f],[change(z=>Fac(z,r,f),stepPower,1,powOne,'hyp')],use('scope_factorization_one',r))
const factorOther=cases(eq(f,0),Pr(i),zeroOther,zeroNotPrime)
lemma('scope_factorization_range_factor_other',[n,i,r,stepE,stepPower,f],[Pr(r),neg(eq(r,i)),Fac(n,i,stepE),P(i,stepE,stepPower),Fac(stepPower,r,f)],eq(f,0),factorOther)
const ownVal=invoke([u,v],[P(i,stepE,u),Fac(u,i,v)],eq(v,stepE),[stepPower,f],[],apply('scope_factorization_prime_pow_self',[i,stepE]))
lemma('scope_factorization_range_factor_own',[n,i,stepE,stepPower,f],[Pr(i),Fac(n,i,stepE),P(i,stepE,stepPower),Fac(stepPower,i,f)],eq(f,stepE),ownVal)
// A finite product graph accumulating all natural bases; nonprime bases
// contribute 1 by their actual zero scalar factorization graph.
const stepParts=(i,x)=>[Fac(n,i,stepE),P(i,stepE,stepPower),E(code,stride,s(i),mul(x,stepPower))]
const stepW=(i,x)=>exists([stepE,stepPower],conj(...stepParts(i,x)))
const stepPred=every([i,x],impl(lt(i,l),E(code,stride,i,x),stepW(i,x)))
const productParts=[E(code,stride,0,1),E(code,stride,l,c),stepPred]
const productGraph=(()=>{const [j,z,ex,po]=vars('idx value exponent power');return exists([code,stride],conj(E(code,stride,0,1),E(code,stride,l,c),every([j,z],impl(lt(j,l),E(code,stride,j,z),exists([ex,po],conj(Fac(n,j,ex),P(j,ex,po),E(code,stride,s(j),mul(z,po))))))))})()
const inv=(i,x)=>{const [r,e,f]=vars('r expTarget expPartial');return and(neg(eq(x,0)),every([r,e,f],impl(Pr(r),Fac(n,r,e),Fac(x,r,f),and(imp(lt(r,i),eq(f,e)),imp(le(i,r),eq(f,0))))))}
const at=i=>{const z=vars('idxValue')[0];return imp(le(i,l),all(z,imp(E(code,stride,i,z),inv(i,z))))}
const baseEq=sameEntry(code,stride,0,x,1)
const baseNonzero=intro(mp(eq(1,0),nonzero(1,posSucc(0)),via(x,sym(baseEq),'hyp')))
const baseZero=invoke([u],[Fac(1,r,u)],eq(u,0),[f],[change(z=>Fac(z,r,f),x,1,baseEq,'hyp')],use('scope_factorization_one',r))
const first=intro(gen(x,intro(both(baseNonzero,gens([r,e,f],intros(3,both(intro(absurd(conflict(r,0,'hyp',zero(r)))),intro(baseZero))))))))
const oldInv=invoke([u],[E(code,stride,i,u)],inv(i,u),[stepOld],[],mp(le(i,l),'hyp',weaken(i,l)))
const getStep=invoke([u],[lt(i,l),E(code,stride,i,u)],stepW(i,u),[stepOld],[],spec(j,all(u,impl(lt(j,l),E(code,stride,j,u),stepW(j,u))),i))
const xEq=sameEntry(code,stride,s(i),x,mul(stepOld,stepPower))
const invTail=(l,c)=>{const [r,e,f]=vars('r e f');return every([r,e,f],impl(Pr(r),Fac(n,r,e),Fac(c,r,f),and(imp(lt(r,l),eq(f,e)),imp(le(l,r),eq(f,0)))))}
const oldNz=['left',invTail(i,stepOld),'hyp']
const prodNZ=nonzero(x,change(z=>lt(0,z),mul(stepOld,stepPower),x,sym(xEq),posMul(stepOld,stepPower,pos(stepOld,oldNz),posPow(n,i,stepE,stepPower))))
const oldV=invoke([u,v,w],[Pr(u),Fac(n,u,v),Fac(stepOld,u,w)],and(imp(lt(u,i),eq(w,v)),imp(le(i,u),eq(w,0))),[r,e,oe],[],['right',neg(eq(stepOld,0)),'hyp'])
const oldLeft=mp(lt(r,i),['left',imp(le(i,r),eq(oe,0)),oldV])
const oldRight=mp(le(i,r),['right',imp(lt(r,i),eq(oe,e)),oldV])
const mult=valMul(stepOld,stepPower,r,f,oe,op,oldNz,nonzero(stepPower,posPow(n,i,stepE,stepPower)),change(z=>Fac(z,r,f),x,mul(stepOld,stepPower),xEq,'hyp'))
const sameR=change(z=>Pr(z),r,i,'hyp','hyp')
const ownValPart=apply('scope_factorization_range_factor_own',[n,i,stepE,stepPower,op],[sameR,'hyp','hyp',change(z=>Fac(stepPower,z,op),r,i,'hyp','hyp')])
const ownEq=apply('scope_factorization_unique',[n,i,stepE,e],['hyp',change(z=>Fac(n,z,e),r,i,'hyp','hyp')])
const ownOld=mp(le(i,r),['right',imp(lt(r,i),eq(oe,e)),oldV],fromEq(i,r,sym()))
const ownResult=via(add(oe,op),mult,rw(oe,0,ownOld,rw(op,stepE,ownValPart,rw(stepE,e,ownEq))))
const otherVal=apply('scope_factorization_range_factor_other',[n,i,r,stepE,stepPower,op])
// r < i.succ gives r≤i; if distinct, strict conversion follows.
const leftStrict=strict(r,i,unsucc(r,i),'hyp')
const leftOtherFixed=via(add(oe,op),mult,rw(oe,e,mp(lt(r,i),['left',imp(le(i,r),eq(oe,0)),oldV],leftStrict),rw(op,0,otherVal)))
const leftCase=intro(cases(eq(f,e),eq(r,i),ownResult,leftOtherFixed))
const rightNe=intro(conflict(i,r,'hyp',fromEq(r,i)))
const rightOther=apply('scope_factorization_range_factor_other',[n,i,r,stepE,stepPower,op],['hyp',rightNe,'hyp','hyp','hyp'])
const rightResult=intro(via(add(oe,op),mult,rw(oe,0,mp(le(i,r),['right',imp(lt(r,i),eq(oe,e)),oldV],weaken(i,r)),rw(op,0,rightOther))))
const valInv=gens([r,e,f],intros(3,getFac(stepOld,r,oe,getFac(stepPower,r,op,both(leftCase,rightResult)))))
const stepBody=have(inv(i,stepOld),oldInv,both(prodNZ,valInv))
const advance=intro(gen(x,intro(obtain(stepOld,E(code,stride,i,stepOld),readEntry(code,stride,i),obtainAll([stepE,stepPower],conj(...stepParts(i,stepOld)),getStep,unpack(stepParts(i,stepOld),'hyp',stepBody))))))
const terminal=invoke([u],[E(code,stride,l,u)],inv(l,u),[c],[],mp(le(l,l),spec(j,at(j),l),refl(l)))
lemma('scope_factorization_range_product_invariant',[n,l,c],[productGraph],inv(l,c),obtainAll([code,stride],conj(...productParts),'hyp',unpack(productParts,'hyp',have(all(i,at(i)),induct(i,first,advance),terminal))))
const support=(n,l)=>{const[r,e]=vars('r v');return every([r,e],impl(Pr(r),le(l,r),Fac(n,r,e),eq(e,0)))}
const valAtEnd=invoke([u,v,w],[Pr(u),Fac(n,u,v),Fac(c,u,w)],and(imp(lt(u,l),eq(w,v)),imp(le(l,u),eq(w,0))),[r,e,f])
const endLeft=sym(mp(lt(r,l),['left',imp(le(l,r),eq(f,0)),valAtEnd]))
const endSupport=invoke([u,v],[Pr(u),le(l,u),Fac(n,u,v)],eq(v,0),[r,e],['hyp',notLt(r,l),'hyp'])
const endRight=via(0,endSupport,sym(mp(le(l,r),['right',imp(lt(r,l),eq(f,e)),valAtEnd],notLt(r,l))))
const allVal=gens([r,e,f],intros(3,cases(eq(e,f),lt(r,l),endLeft,endRight)))
const bothVal=unpack([neg(eq(c,0)),invTail(l,c)],apply('scope_factorization_range_product_invariant',[n,l,c]),invoke([b],[neg(eq(n,0)),neg(eq(b,0)),sameVals(n,b)],eq(n,b),[c],['hyp','hyp',allVal],spec(a,prop(a),n,use('scope_factorization_scalar_ext_direct'))))
lemma('scope_factorization_range_product_bound',[n,l,c],[neg(eq(n,0)),support(n,l),productGraph],eq(c,n),sym(bothVal))
const k=vars('column')[0]
const chooseG=Choose(n,k,x)
// A deliberately explicit graph for the actual choose output; same product
// recurrence instantiated at that output (not arbitrary prime subset).
const prodFor=(n0,l0,c0)=>{const [a,b,i,x,e,y]=vars('a b i x exp pow');return exists([a,b],conj(E(a,b,0,1),E(a,b,l0,c0),every([i,x],impl(lt(i,l0),E(a,b,i,x),exists([e,y],conj(Fac(n0,i,e),P(i,e,y),E(a,b,s(i),mul(x,y))))))))}
const supportChoose=gens([r,e],intros(3,invoke([u,v],[Choose(n,k,u),Fac(u,r,v)],eq(v,0),[x,e],[],apply('scope_factorization_choose_zero_of_lt',[r,n,k],['hyp']))))
lemma('scope_factorization_choose_range_product',[n,k,x,c],[le(k,n),chooseG,prodFor(x,s(n),c)],eq(c,x),apply('scope_factorization_range_product_bound',[x,s(n),c],[nonzero(x,choosePos(n,k,x)),supportChoose,'hyp']))
const selfSupport=gens([r,e],intros(3,invoke([u],[Fac(n,r,u)],eq(u,0),[e],[],apply('scope_factorization_eq_zero_of_lt',[n,r],[ltLe(n,l,r)]))))
lemma('scope_factorization_all_range_product',[n,l,c],[neg(eq(n,0)),lt(n,l),prodFor(n,l,c)],eq(c,n),apply('scope_factorization_range_product_bound',[n,l,c],['hyp',selfSupport,'hyp']))
import {entries} from '../../tools/calculus.mjs'
const formula=id=>{const r=entries.get(id);return every(r.xs,impl(...r.hs,r.goal))}
lemma('scope_factorization_range_product_bundle',[],[],and(formula('scope_factorization_choose_range_product'),formula('scope_factorization_all_range_product')),both(use('scope_factorization_choose_range_product'),use('scope_factorization_all_range_product')))
const id=process.argv[2]??'scope_factorization_range_product_bundle',req=request(id),task=[req[0],req[1],'?'];if(process.env.BUILD_ONLY){console.log(id,JSON.stringify(task).length,JSON.stringify(req).length);process.exit(0)}const worker=prover([])
try{if(process.env.TRIAL_ONLY){const r=await worker.trials(task,[req[2]]);console.log(JSON.stringify(r.results?.[0]?.issues?.slice(0,8)),r.ok)}else{const r=await worker.verify(task,req);console.log(r.ok,r.kernel,JSON.stringify(r.trial?.issues?.slice(0,2)));if(r.ok&&r.kernel)saveResult(r,here('.work/choose-carry-count/graph-'+id))}}finally{await worker.close()}
