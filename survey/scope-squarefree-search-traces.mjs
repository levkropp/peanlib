import '../tools/proofs.mjs'
import {entries,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,ex,gen,gens,intro,intros,mp,both,left,right,lemma,apply,use,request,witness,via,sym,rw,cases,absurd,have,invoke,spec,induct,obtain,unpack} from '../tools/calculus.mjs'
import {refl,zero,change,weaken,strict,unsucc,eqLE,trans,ne,notLt,conflict,times} from '../tools/order.mjs'
import {divides as dvd,prime as Pr} from '../tools/sequence.mjs'
import {coprime as C,odd as Odd} from '../tools/graphs.mjs'
import {pos,dvdLE,factor,forward,reverse} from '../tools/divisibility.mjs'
import {dividesThrough} from '../tools/euclid.mjs'
import {nonzero,primeNz,primeNu} from '../tools/prime.mjs'
import {cancelCoprime} from '../tools/scaling.mjs'
import {cProduct} from '../tools/totient-period.mjs'
import {mulCancel} from '../tools/mod-cancel.mjs'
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
const ids=['sq_candidate_prime','sq_small_start','sq_small_transfer','sq_small_promote','sq_strip_prime_square','sq_small_stop','sq_nonunit_square','mul_quotient_of_dvd','nat_prime_two','nat_prime_dvd_prime_iff_eq']
const form=id=>{const r=entries.get(id);return every(r.xs,impl(...r.hs,r.goal))}
function packAll(ps){return ps.length===1?ps[0]:both(ps[0],packAll(ps.slice(1)))}
lemma('scope_squarefree_search',[],[],conj(...ids.map(form)),packAll(ids.map(x=>use(x))))
if(process.argv.includes('--debug')){const r=request('scope_squarefree_search');console.log(r[2][1][53][0]);console.log(JSON.stringify(r[2][1][53][2]).slice(-3000));process.exit(0)}
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover([])
try{const proof=request('scope_squarefree_search'),result=await worker.verify([...proof.slice(0,2),'?'],proof);if(!result.ok){console.log(JSON.stringify({keys:Object.keys(result.trial),issues:result.trial.issues?.map(x=>({reason:x.reason,path:x.path,goal:x.goal?.toString().slice(0,250)})),error:result.trial.error}));process.exitCode=1}else{const rec=saveResult(result,join(out,'scope_squarefree_search'));console.log(rec.arithmetic?.statement??'NEGATIVE ONLY')}}finally{await worker.close()}
