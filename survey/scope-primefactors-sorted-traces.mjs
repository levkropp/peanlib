import '../tools/proofs.mjs'
import {entries,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,ex,gens,gen,intro,intros,mp,both,left,right,unpack,obtain,witness,via,sym,lemma,apply,use,have,invoke,spec,request,cases,absurd,induct} from '../tools/calculus.mjs'
import {refl,zero,plus,times,weaken,change,convert,ltLe,leLt,posSucc,posPred,succLe,strict,unsucc,trans,notLt,eqLE,ne,conflict} from '../tools/order.mjs'
import {divides as dvd,prime as Pr,entry as E} from '../tools/sequence.mjs'
import {reverse,forward,pos} from '../tools/divisibility.mjs'
import {quotient as Q} from '../tools/graphs.mjs'
import {readEntry,sameEntry} from '../tools/entry.mjs'
import {factorRight} from '../tools/scaling.mjs'
import {dividesThrough,selfDvd} from '../tools/euclid.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {mkdirSync} from 'node:fs'
import {join,resolve} from 'node:path'
import assert from 'node:assert/strict'
const [n,k,m,d,t,j,h]=vars('number candidate least divisor half instDiv prev')
const noSmall=(n,k)=>{const d=v('small');return every([d],impl(lt(1,d),lt(d,k),neg(dvd(d,n))))}
const least=(n,m)=>conj(lt(1,m),dvd(m,n),noSmall(n,m))
const smallBase=gen(d,intros(2,change(x=>neg(dvd(x,n)),2,d,sym(eqLE(d,2,unsucc(d,2,'hyp'),'hyp')),'hyp')))
lemma('minfac_nosmall_three',[n],[neg(dvd(2,n))],noSmall(n,3),smallBase)
lemma('minfac_even_least',[n],[dvd(2,n)],least(n,2),both(refl(2),both('hyp',gen(d,intros(2,absurd(conflict(d,2)))))))
const oddK=add(mul(2,t),1)
const K2=s(s(oddK))
const early=invoke([j],[lt(1,j),lt(j,oddK)],neg(dvd(j,n)),[d])
const equalCase=change(x=>neg(dvd(x,n)),oddK,d,sym(),'hyp')
const nextEqual=eqLE(d,s(oddK),unsucc(d,s(oddK),'hyp'),strict(oddK,d,notLt(d,oddK),intro(mp(eq(d,oddK),'hyp',sym()))))
const evenNext=witness(s(t),via(s(oddK),'ring',sym(nextEqual)))
const impossible=intro(mp(dvd(2,n),'hyp',dividesThrough(2,d,n,evenNext,'hyp')))
const extend=gen(d,intros(2,cases(neg(dvd(d,n)),lt(d,oddK),early,cases(neg(dvd(d,n)),eq(d,oddK),equalCase,impossible))))
lemma('minfac_nosmall_advance',[n,t],[noSmall(n,oddK),neg(dvd(oddK,n)),neg(dvd(2,n))],noSmall(n,K2),extend)
const below=gen(d,intros(2,invoke([j],[lt(1,j),lt(j,k)],neg(dvd(j,n)),[d],['hyp',change(x=>lt(d,x),s(h),k,sym(),succLe(d,h))])))
const sqBound=change(x=>lt(n,mul(x,x)),k,s(h),'hyp','hyp')
const primeStop=obtain(h,eq(k,s(h)),posPred(k,weaken(1,k)),apply('prime_of_no_small_divisor',[n,h],['hyp',sqBound,below]))
lemma('minfac_terminal_prime',[n,k],[lt(1,n),lt(1,k),lt(n,mul(k,k)),noSmall(n,k)],Pr(n),primeStop)
const primeNosmall=gen(d,intros(3,mp(Pr(n),apply('nat_not_prime_of_dvd_of_lt',[d,n]),apply('minfac_terminal_prime',[n,k]))))
lemma('minfac_terminal_least',[n,k],[lt(1,n),lt(1,k),lt(n,mul(k,k)),noSmall(n,k)],least(n,n),both('hyp',both(selfDvd(n),primeNosmall)))
const leastPrimeProof=unpack([lt(1,m),dvd(m,n),noSmall(n,m)],'hyp',
  reverse(Pr(m),and(lt(1,m),noSmall(m,m)),use('nat_prime_def_lt_prime',m),
    both('hyp',gen(d,intros(3,invoke([j],[lt(1,j),lt(j,m),dvd(j,n)],'bot',[d],['hyp','hyp',dividesThrough(d,m,n)]))))))
lemma('minfac_least_prime',[n,m],[least(n,m)],Pr(m),leastPrimeProof)
const append=entries.get('beta_append')
const formula=id=>{const r=entries.get(id);return every(r.xs,impl(...r.hs,r.goal))}
function bundle(id,claims){function pack(ps){return ps.length===1?ps[0]:both(ps[0],pack(ps.slice(1)))}return lemma(id,[],[],conj(...claims.map(formula)),pack(claims.map(x=>use(x))))}
bundle('scope_minfac_search',['minfac_nosmall_three','minfac_even_least','minfac_nosmall_advance','minfac_terminal_least','minfac_least_prime'])

const [qstate,pfac]=vars('nextState nextFactor')
const orderLeast=unpack([lt(1,m),dvd(m,n),noSmall(n,m)],'hyp',notLt(pfac,m,intro(invoke([j],[lt(1,j),lt(j,m),dvd(j,n)],'bot',[pfac]))))
lemma('minfac_least_order',[n,m,pfac],[least(n,m),lt(1,pfac),dvd(pfac,n)],le(m,pfac),orderLeast)
const quotProduct=apply('mul_quotient_of_dvd',[m,n,qstate])
const qDvd=witness(m,via(mul(m,qstate),'ring',quotProduct))
const pDvd=dividesThrough(pfac,qstate,n,'hyp',qDvd)
const nextOrder=unpack([lt(1,m),dvd(m,n),noSmall(n,m)],'hyp',unpack([lt(1,pfac),dvd(pfac,qstate),noSmall(qstate,pfac)],'hyp',apply('minfac_least_order',[n,m,pfac],['hyp','hyp',pDvd])))
lemma('minfac_next_order',[n,qstate,m,pfac],[least(n,m),least(qstate,pfac),Q(n,m,qstate)],le(m,pfac),nextOrder)
const [aa,bb,len,ind,ii,xx,yy,zz,ti,tx,ty,outI,outJ,outX,outY]=vars('code stride len later index valLeft valRight valPrev instIndex instLeft instRight outI outJ outLeft outRight')
const adjacency=every([ti,tx,ty],impl(lt(s(ti),len),E(aa,bb,ti,tx),E(aa,bb,s(ti),ty),le(tx,ty)))
const row=j=>{const [i,x,y]=vars('earlier left right');return every([i,x,y],impl(lt(i,j),E(aa,bb,i,x),E(aa,bb,j,y),le(x,y)))}
const S=j=>imp(lt(j,len),row(j))
const base=intro(gens([ii,xx,yy],intros(3,absurd(conflict(ii,0,'hyp',zero(ii))))))
const nextLe=invoke([ti,tx,ty],[lt(s(ti),len),E(aa,bb,ti,tx),E(aa,bb,s(ti),ty)],le(tx,ty),[ind,zz,yy])
const eqLeft=change(t=>E(aa,bb,t,xx),ii,ind,'hyp','hyp')
const sameLeft=sameEntry(aa,bb,ind,xx,zz,eqLeft,'hyp')
const equal=change(t=>le(t,yy),zz,xx,sym(sameLeft),nextLe)
const oldI=invoke([ti,tx,ty],[lt(ti,ind),E(aa,bb,ti,tx),E(aa,bb,ind,ty)],le(tx,ty),[ii,xx,zz],[strict(ii,ind,unsucc(ii,ind,'hyp'),'hyp'),'hyp','hyp'],mp(lt(ind,len),'hyp',ltLe(ind,s(ind),len,refl(s(ind)),weaken(s(ind),len,'hyp'))))
const earlier=trans(xx,zz,yy,oldI,nextLe)
const advance=intro(gens([ii,xx,yy],intros(3,obtain(zz,E(aa,bb,ind,zz),readEntry(aa,bb,ind),cases(le(xx,yy),eq(ii,ind),equal,earlier)))))
const res=have(all(ind,S(ind)),induct(ind,base,advance),invoke([ti,tx,ty],[lt(ti,outJ),E(aa,bb,ti,tx),E(aa,bb,outJ,ty)],le(tx,ty),[outI,outX,outY],[],mp(lt(outJ,len),spec(ti,S(ti),outJ),'hyp')))
lemma('factor_sorted_trace',[aa,bb,len,outI,outJ,outX,outY],[lt(outI,outJ),lt(outJ,len),E(aa,bb,outI,outX),E(aa,bb,outJ,outY),adjacency],le(outX,outY),res)
bundle('scope_primefactors_sorted',['beta_append','minfac_nosmall_three','minfac_even_least','minfac_nosmall_advance','minfac_terminal_least','minfac_next_order','factor_sorted_trace'])
bundle('scope_primefactors_sorted_cons',['beta_append','minfac_nosmall_three','minfac_even_least','minfac_nosmall_advance','minfac_terminal_least','minfac_next_order','factor_sorted_trace','minfac_least_prime'])
const ids=['scope_primefactors_sorted_cons']
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover([]);let failures=0
try{for(const id of ids){const proof=request(id),task=[...proof.slice(0,2),'?'];const result=await worker.verify(task,proof);if(!result.ok){failures++;console.log(id,JSON.stringify(result.trial.issues.map(({reason,path})=>({reason,path}))));continue}const rec=saveResult(result,join(out,id));console.log(id,rec.arithmetic?.statement??'NEGATIVE ONLY')}}finally{await worker.close()}
assert.equal(failures,0)
