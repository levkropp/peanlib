import '../../tools/proofs.mjs'
import {entries,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,ex,gens,gen,intro,intros,mp,both,left,right,unpack,obtain,witness,via,sym,lemma,apply,use,have,invoke,spec,request,cases,absurd} from '../../tools/calculus.mjs'
import {refl,zero,plus,times,weaken,change,convert,ltLe,leLt,posSucc,posPred,succLe,strict,unsucc,notLt,eqLE,ne,conflict,timesLt} from '../../tools/order.mjs'
import {divides as dvd,prime as Pr} from '../../tools/sequence.mjs'
import {reverse,forward,pos} from '../../tools/divisibility.mjs'
import {dividesThrough,selfDvd} from '../../tools/euclid.mjs'
import {prover,saveResult} from '../../tools/prover.mjs'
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

import {linearScript} from '../../tools/linear-search.mjs';
import {json,sha,line} from '../../tools/environment.mjs';
import {saveCompactPlan} from './plan-compact.mjs';
const forms=[],proofs=[],known=new Set(json('pa.json').map(e=>e[0])),lib=new Map();
function req(name){const r=request(name);forms.push(r[1]);if(r[2][0]==='library'){for(const e of r[2][1].filter(e=>!known.has(e[0]))){if(lib.has(e[0])&&JSON.stringify(lib.get(e[0]))!==JSON.stringify(e))throw Error('conflict '+e[0]);lib.set(e[0],e)}proofs.push(r[2][2]);}else proofs.push(r[2]);}
for(const name of ['minfac_nosmall_three','minfac_even_least','minfac_nosmall_advance','minfac_terminal_least','minfac_least_prime'])req(name);
const [p,q]=vars('primeFactor tailFactor');
lemma('prime_induction_tail_decreases',[p,q],[lt(1,p),lt(0,q)],lt(q,mul(p,q)),change(x=>lt(x,mul(p,q)),mul(1,q),q,use('one_mul',q),timesLt(1,p,q,q,'hyp','hyp',refl(q))));
req('prime_induction_tail_decreases');
const ast=['and',forms.slice(0,5).reduceRight((r,l)=>['and',l,r]),forms[5]],proof=['library',[...lib.values()],['both',proofs.slice(0,5).reduceRight((r,l)=>['both',l,r]),proofs[5]]],task=['pa',ast,'?'],id='natprimeind_'+sha(line(task)).slice(0,16),P='Peanlib.NatPrimeIndExact.',rows=[];
rows.push({name:'induction_on_primes',task,ast,proof,id,binders:['motive','zero','one','step','n'],host:P+'inductPrime certificate zero one step n',normalizedType:`∀ {motive:Nat→Prop} (zero:motive 0) (one:motive 1) (step:∀ p a,${P}PrimeCF p→motive a→motive (p*a)),∀ n,motive n`,normalizedOnly:true,natMinFacAuxSupport:true,natPrimeIndSupport:true});
rows.push({name:'Nat.prime_composite_induction',task,ast,proof,id,binders:['motive','zero','one','prime','mul','n'],host:P+'composite certificate zero one prime mul n',normalizedType:`∀ {motive:Nat→Prop} (zero:motive 0) (one:motive 1) (prime:∀ p,${P}PrimeCF p→motive p) (mul:∀ a,2≤a→motive a→∀ b,2≤b→motive b→motive (a*b)) (n:Nat),motive n`,normalizedOnly:true,natMinFacAuxSupport:true,natPrimeIndSupport:true});
const compact=saveCompactPlan('.work/fin-functions/plans-nat-prime-ind-exact.json',rows);console.log(id,compact.expandedSHA256,rows.length);
