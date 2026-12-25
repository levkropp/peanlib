import '../tools/proofs.mjs'
import {entries,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,ex,gen,gens,intro,intros,mp,both,pack,left,right,lemma,apply,use,request,witness,via,sym,rw,cases,absurd,have,invoke,spec,induct,obtain,unpack} from '../tools/calculus.mjs'
import {refl,zero,change,weaken,strict,unsucc,eqLE,trans,ne,notLt,conflict,times,timesLt,prev,succLe} from '../tools/order.mjs'
import {divides as dvd,prime as Pr} from '../tools/sequence.mjs'
import {coprime as C,odd as Odd,power as P} from '../tools/graphs.mjs'
import {pos,dvdLE,factor,forward,reverse,iff} from '../tools/divisibility.mjs'
import {dividesThrough} from '../tools/euclid.mjs'
import {nonzero,primeNz,primeNu} from '../tools/prime.mjs'
import {cancelCoprime} from '../tools/scaling.mjs'
import {cProduct} from '../tools/totient-period.mjs'
import {mulCancel} from '../tools/mod-cancel.mjs'
import {samePower} from '../tools/recursion.mjs'
import {stepPower} from '../tools/power.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {mkdirSync} from 'node:fs'
import {join,resolve} from 'node:path'
const Small=(n,k)=>{const d=v('smallDivisor');return all(d,impl(lt(1,d),lt(d,k),dvd(d,n),'bot'))}
const SF=n=>{const p=v('squarePrime');return all(p,impl(Pr(p),dvd(mul(p,p),n),'bot'))}
const [n,k,q,p,d,x,w,t,j]=vars('number candidate quotient prime divisor witness multiplier half formal')
const kNZ=nonzero(k,weaken(1,k))
const dNZ=intro(mp(eq(k,0),kNZ,apply('dvd_zero_left',[k],[change(t=>dvd(t,k),d,0,'hyp','hyp')])))
const dp=pos(d,dNZ)
const oneLt=strict(1,d,dp,intro(mp(eq(d,1),'hyp',sym())))
const below=strict(d,k,dvdLE(d,k,'hyp',kNZ))
const smallBad=invoke([j],[lt(1,j),lt(j,k),dvd(j,n)],'bot',[d],[oneLt,below,dividesThrough(d,k,n)])
lemma('sq_candidate_prime',[n,k],[lt(1,k),dvd(k,n),Small(n,k)],Pr(k),both('hyp',gen(d,intros(2,['dne',intro(smallBad)]))))
lemma('sq_small_start',[n],[neg(dvd(2,n))],Small(n,3),gen(d,intros(3,mp(dvd(2,n),'hyp',
  change(t=>dvd(t,n),d,2,eqLE(d,2,unsucc(d,2),'hyp'),'hyp')))))
lemma('sq_small_transfer',[k,n,q],[dvd(q,n),Small(n,k)],Small(q,k),gen(d,intros(3,
  invoke([j],[lt(1,j),lt(j,k),dvd(j,n)],'bot',[d],['hyp','hyp',dividesThrough(d,q,n)]))))
const noK=mp(dvd(k,n),'hyp',change(t=>dvd(t,n),d,k,'hyp','hyp'))
const asNext=eqLE(d,s(k),unsucc(d,s(k),change(t=>lt(d,t),add(k,2),s(s(k)),'ring','hyp')),strict(k,d,notLt(d,k),intro(mp(eq(d,k),'hyp',sym()))))
const evenD=obtain(t,eq(k,add(mul(2,t),1)),'hyp',witness(s(t),via(add(k,1),rw(k,add(mul(2,t),1),'hyp','ring'),s(k),'ring',sym(asNext))))
const noEven=invoke([j],[lt(1,j),lt(j,k),dvd(j,n)],'bot',[2],[refl(2),'hyp',dividesThrough(2,d,n,evenD,'hyp')])
const oldSmall=invoke([j],[lt(1,j),lt(j,k),dvd(j,n)],'bot',[d])
lemma('sq_small_promote',[n,k],[lt(2,k),Odd(k),Small(n,k),neg(dvd(k,n))],Small(n,add(k,2)),
  gen(d,intros(3,cases('bot',lt(d,k),oldSmall,cases('bot',eq(d,k),noK,noEven)))))
const primeDiv=forward(dvd(p,k),eq(p,k),apply('nat_prime_dvd_prime_iff_eq',[p,k]))
const notPD=intro(mp(eq(p,k),'hyp',primeDiv))
const cp=reverse(C(p,k),neg(dvd(p,k)),apply('nat_prime_coprime_iff_not_dvd',[p,k]),notPD)
const cpp=cProduct(p,p,k,cp,cp)
const drop=cancelCoprime(mul(p,p),q,k,change(t=>dvd(mul(p,p),t),n,mul(q,k),via(mul(k,q),sym(),'ring'),'hyp'),cpp)
const same=change(t=>dvd(mul(t,t),n),p,k,'hyp','hyp')
const cancel=mulCancel(mul(k,w),q,k,via(mul(mul(k,k),w),'ring',n,'hyp',mul(k,q),sym(),'ring'),primeNz(k))
const repeatBad=factor(mul(k,k),n,w,mp(dvd(k,q),'hyp',witness(w,cancel)),same)
lemma('sq_strip_prime_square',[n,k,q,p],[Pr(k),Pr(p),eq(mul(k,q),n),neg(dvd(k,q)),dvd(mul(p,p),n)],dvd(mul(p,p),q),
  cases(dvd(mul(p,p),q),eq(p,k),absurd(repeatBad),drop))
const subSelf=dividesThrough(p,mul(p,p),n,witness(p),'hyp')
const noPk=invoke([j],[lt(1,j),lt(j,k),dvd(j,n)],'bot',[p],[apply('nat_prime_one_lt',[p]),'hyp',subSelf])
const pGe=notLt(p,k,intro(noPk))
const sqLe=times(k,p,k,p,pGe,pGe)
const pBound=dvdLE(mul(p,p),n)
const contradiction=conflict(n,mul(k,k),'hyp',trans(mul(k,k),mul(p,p),n,sqLe,pBound))
lemma('sq_small_stop',[n,k],[neg(eq(n,0)),lt(n,mul(k,k)),Small(n,k)],SF(n),gen(p,intros(2,contradiction)))
const pw=dividesThrough(mul(p,p),mul(x,x),n,witness(mul(w,w),rw(x,mul(p,w),sym(),'ring')),'hyp')
const existsP=forward(neg(eq(x,1)),ex(p,and(Pr(p),dvd(p,x))),use('nat_ne_one_iff_exists_prime_dvd',x))
lemma('sq_nonunit_square',[n,x],[neg(eq(x,1)),dvd(mul(x,x),n)],ex(p,and(Pr(p),dvd(mul(p,p),n))),
  obtain(p,and(Pr(p),dvd(p,x)),existsP,unpack([Pr(p),dvd(p,x)],'hyp',factor(p,x,w,witness(p,both('hyp',pw))))))
{
const [p,q]=vars('prime testPrime')
const same=forward(dvd(q,p),eq(q,p),apply('nat_prime_dvd_prime_iff_eq',[q,p]),dividesThrough(q,mul(q,q),p,witness(q),'hyp'))
const primeBig=apply('nat_prime_one_lt',[p])
const primePos=apply('nat_prime_pos',[p])
const strictSq=change(t=>lt(t,mul(p,p)),mul(1,p),p,'ring',timesLt(1,p,p,p,primeBig,primePos,refl(p)))
const sqDvd=change(t=>dvd(mul(t,t),p),q,p,same,'hyp')
const sqBound=dvdLE(mul(p,p),p,sqDvd,primeNz(p))
lemma('sq_prime_sf',[p],[Pr(p)],SF(p),gen(q,intros(2,conflict(p,mul(p,p),strictSq,sqBound))))
}
{
const [a,b,p,d,q,x,y]=vars('left right prime common candidate multiplier leftFactor rightFactor')
const prod=mul(a,b)
const sqA=gen(p,intros(2,invoke([x],[Pr(x),dvd(mul(x,x),prod)],'bot',[p],['hyp',dividesThrough(mul(p,p),a,prod,'hyp',witness(b))])))
const sqB=gen(p,intros(2,invoke([x],[Pr(x),dvd(mul(x,x),prod)],'bot',[p],['hyp',dividesThrough(mul(p,p),b,prod,'hyp',witness(a,'ring'))])))
const pExists=forward(neg(eq(d,1)),ex(p,and(Pr(p),dvd(p,d))),use('nat_ne_one_iff_exists_prime_dvd',d))
const pA=dividesThrough(p,d,a),pB=dividesThrough(p,d,b)
const sqProd=factor(p,a,x,factor(p,b,y,witness(mul(x,y),rw(a,mul(p,x),sym(),rw(b,mul(p,y),sym(),'ring'))),pB),pA)
const cop=gen(d,intros(2,['dne',intro(obtain(p,and(Pr(p),dvd(p,d)),pExists,unpack([Pr(p),dvd(p,d)],'hyp',
  invoke([q],[Pr(q),dvd(mul(q,q),prod)],'bot',[p],['hyp',sqProd]))))]))
const leftSide=both(cop,both(sqA,sqB))
const split=forward(dvd(p,prod),orDvd(p,a,b),apply('nat_prime_dvd_mul',[p,a,b]),dividesThrough(p,mul(p,p),prod,witness(p),'hyp'))
function orDvd(p,a,b){return ['either',dvd(p,a),dvd(p,b)]}
// Euclid lemma as a case split directly, avoiding the concrete either constructor.
const notB=intro(mp(eq(p,1),primeNu(p),apply('nat_eq_one_of_dvd_coprimes',[a,b,p])))
const notA=intro(mp(eq(p,1),primeNu(p),apply('nat_eq_one_of_dvd_coprimes',[a,b,p])))
const copB=reverse(C(p,b),neg(dvd(p,b)),apply('nat_prime_coprime_iff_not_dvd',[p,b]),notB)
const copA=reverse(C(p,a),neg(dvd(p,a)),apply('nat_prime_coprime_iff_not_dvd',[p,a]),notA)
const inA=invoke([q],[Pr(q),dvd(mul(q,q),a)],'bot',[p],['hyp',cancelCoprime(mul(p,p),a,b,'hyp',cProduct(p,p,b,copB,copB))])
const inB=invoke([q],[Pr(q),dvd(mul(q,q),b)],'bot',[p],['hyp',cancelCoprime(mul(p,p),b,a,change(t=>dvd(mul(p,p),t),prod,mul(b,a),'ring','hyp'),cProduct(p,p,a,copA,copA))])
const notInA=mp(dvd(p,prod),apply('nat_prime_not_dvd_mul',[p,a,b]),dividesThrough(p,mul(p,p),prod,witness(p),'hyp'))
const rightSide=gen(p,intros(2,cases('bot',dvd(p,a),inA,cases('bot',dvd(p,b),inB,notInA))))
lemma('sq_product_iff',[a,b],[],iff(SF(prod),and(C(a,b),and(SF(a),SF(b)))),
  both(intro(leftSide),intro(unpack([C(a,b),SF(a),SF(b)],'hyp',rightSide))))
}
{
const [n,k,z,j,p]=vars('base exponent value pred prime')
const jNZ=intro(mp(eq(k,1),'hyp',via(s(j),'hyp',rw(j,0,'hyp','ring'))))
const twoLe=obtain(j,eq(k,s(j)),prev(k),change(t=>le(2,t),s(j),k,sym(),succLe(1,j,pos(j,jNZ))))
const sqGraph=stepPower(n,1,n,use('power_at_one',n))
const sqDiv=apply('power_dvd_of_le',[n,2,k,mul(n,n),z],[twoLe,sqGraph,'hyp'])
const noK1=obtain(p,and(Pr(p),dvd(mul(p,p),z)),apply('sq_nonunit_square',[z,n],['hyp',sqDiv]),unpack([Pr(p),dvd(mul(p,p),z)],'hyp',
  invoke([j],[Pr(j),dvd(mul(j,j),z)],'bot',[p])))
const kOne=['dne',intro(noK1)]
const zEq=samePower(n,1,z,n,change(t=>P(n,t,z),k,1,'hyp','hyp'),use('power_at_one',n))
const lhs=have(eq(k,1),kOne,both(change(t=>SF(t),z,n,zEq,'hyp'),'hyp'))
const rhs=unpack([SF(n),eq(k,1)],'hyp',change(t=>SF(t),n,z,sym(zEq),'hyp'))
lemma('sq_power_iff',[n,k,z],[neg(eq(n,1)),neg(eq(k,0)),P(n,k,z)],iff(SF(z),and(SF(n),eq(k,1))),both(intro(lhs),intro(rhs)))
}
{
const [n,m,p,q]=vars('number nonunit prime multiplier')
const existsP=forward(neg(eq(m,1)),ex(p,and(Pr(p),dvd(p,m))),use('nat_ne_one_iff_exists_prime_dvd',m),intro(mp(eq(1,m),ne(1,m),sym())))
const square=factor(p,m,q,dividesThrough(mul(p,p),mul(m,m),n,witness(mul(q,q),rw(m,mul(p,q),sym(),'ring')),'hyp'))
lemma('sq_nonunit_square_bound',[n,m],[lt(1,m),dvd(mul(m,m),n)],ex(p,conj(Pr(p),dvd(mul(p,p),n),le(p,m))),
  obtain(p,and(Pr(p),dvd(p,m)),existsP,unpack([Pr(p),dvd(p,m)],'hyp',
  witness(p,pack('hyp',square,dvdLE(p,m,'hyp',nonzero(m,weaken(1,m))))))))
}
{
const [n,k,d,p,j]=vars('number lowerBound divisor prime formal')
const primeOnly=all(p,impl(Pr(p),dvd(p,n),le(k,p)))
const existsP=forward(neg(eq(d,1)),ex(p,and(Pr(p),dvd(p,d))),use('nat_ne_one_iff_exists_prime_dvd',d),intro(mp(eq(1,d),ne(1,d),sym())))
const pBound=dvdLE(p,d,'hyp',nonzero(d,weaken(1,d)))
const kBound=invoke([j],[Pr(j),dvd(j,n)],le(k,j),[p],['hyp',dividesThrough(p,d,n)])
lemma('sq_small_from_primes',[n,k],[primeOnly],Small(n,k),
  gen(d,intros(3,obtain(p,and(Pr(p),dvd(p,d)),existsP,unpack([Pr(p),dvd(p,d)],'hyp',conflict(d,k,'hyp',trans(k,p,d,kBound,pBound)))))))
}
const baseIds=['sq_candidate_prime','sq_small_start','sq_small_transfer','sq_small_promote','sq_strip_prime_square','sq_small_stop','sq_nonunit_square','mul_quotient_of_dvd','nat_prime_two','nat_prime_dvd_prime_iff_eq']
const extraIds=['sq_prime_sf','sq_product_iff','sq_power_iff','sq_nonunit_square_bound','power_total','sq_small_from_primes','nat_prime_dvd_mul']
const form=id=>{const r=entries.get(id);return every(r.xs,impl(...r.hs,r.goal))}
function packAll(ps){return ps.length===1?ps[0]:both(ps[0],packAll(ps.slice(1)))}
lemma('scope_squarefree_minprop',[],[],and(conj(...baseIds.map(form)),conj(...extraIds.map(form))),both(packAll(baseIds.map(x=>use(x))),packAll(extraIds.map(x=>use(x)))))
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover([])
try{const proof=request('scope_squarefree_minprop'),result=await worker.verify([...proof.slice(0,2),'?'],proof);if(!result.ok){console.log(JSON.stringify({keys:Object.keys(result.trial),issues:result.trial.issues?.map(x=>({reason:x.reason,path:x.path,goal:x.goal?.toString().slice(0,250)})),error:result.trial.error}));process.exitCode=1}else{const rec=saveResult(result,join(out,'scope_squarefree_minprop'));console.log(rec.arithmetic?.statement??'NEGATIVE ONLY')}}finally{await worker.close()}
