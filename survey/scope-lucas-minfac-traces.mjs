import '../tools/proofs.mjs'
import './scope-lucas-mersenne-helpers.mjs'
import {power as P,odd as O,remainder as R} from '../tools/graphs.mjs'
import {prev} from '../tools/order.mjs'
import {entries,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,ex,gens,gen,intro,intros,mp,both,left,right,unpack,obtain,witness,via,sym,lemma,apply,use,have,invoke,spec,request,cases,absurd} from '../tools/calculus.mjs'
import {refl,zero,plus,times,weaken,change,convert,ltLe,leLt,posSucc,posPred,succLe,strict,unsucc,notLt,eqLE,ne,conflict} from '../tools/order.mjs'
import {divides as dvd,prime as Pr} from '../tools/sequence.mjs'
import {reverse,forward,pos} from '../tools/divisibility.mjs'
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

const minGraph=(n,m)=>conj(impl(eq(n,1),eq(m,1)),impl(neg(eq(n,1)),least(n,m)))
const powGraph=(p,n)=>P(2,p,s(n))
const [p,r,z]=vars('llp llr llz')
const nGt=reverse(lt(1,n),lt(1,p),apply('scope_mersenne_one_lt',[p,n],['hyp']),'hyp')
const nNotOne=intro(mp(lt(1,1),use('lt_irrefl',1),change(x=>lt(1,x),n,1,'hyp',nGt)))
const hasLeast=mp(neg(eq(n,1)),right(impl(eq(n,1),eq(m,1)),'hyp'),nNotOne)
const mGe2=left(conj(dvd(m,n),noSmall(n,m)),hasLeast)
const mDvd=left(noSmall(n,m),right(lt(1,m),hasLeast))
const odd=reverse(O(n),neg(eq(p,0)),apply('scope_mersenne_odd',[p,n],['hyp']),intro(conflict(1,0,change(x=>lt(1,x),p,0,'hyp','hyp'),zero(1))))
const neq=apply('odd_ne_two_of_dvd_nat',[m,n],[odd,mDvd])
lemma('scope_ll_q_gt_two',[p,n,m],[lt(1,p),powGraph(p,n),minGraph(n,m)],lt(2,m),strict(2,m,mGe2,intro(mp(eq(m,2),neq,sym()))))
const dvdOne=witness(1,via(m,'ring',1,mp(eq(n,1),left(impl(neg(eq(n,1)),least(n,m)),'hyp'),'hyp'),sym('hyp')))
const normalDvd=left(noSmall(n,m),right(lt(1,m),mp(neg(eq(n,1)),right(impl(eq(n,1),eq(m,1)),'hyp'),'hyp')))
const allDvd=cases(dvd(m,n),eq(n,1),dvdOne,normalDvd)
lemma('scope_ll_minfac_dvd',[n,m],[minGraph(n,m)],dvd(m,n),allDvd)
lemma('scope_ll_minfac_rem',[n,m,r],[minGraph(n,m),R(n,m,r)],eq(r,0),reverse(eq(r,0),dvd(m,n),apply('remainder_eq_zero_iff_dvd',[n,m,r]),apply('scope_ll_minfac_dvd',[n,m])))
bundle('scope_lucas_minfac',['beta_append','scope_minfac_search','scope_ll_q_gt_two','scope_ll_minfac_rem'])
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover([]);try{const id='scope_lucas_minfac',proof=request(id),task=[...proof.slice(0,2),'?'];const result=await worker.verify(task,proof);if(!result.ok){console.log(JSON.stringify(result.trial.issues.map(({reason,path,goal})=>({reason,path,goal}))));process.exitCode=1}else console.log(saveResult(result,join(out,id)).arithmetic?.statement??'negative')}finally{await worker.close()}
