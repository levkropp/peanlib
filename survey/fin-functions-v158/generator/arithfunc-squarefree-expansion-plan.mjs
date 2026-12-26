import '../../tools/proofs.mjs'
import {vars,mul,eq,neg,and,conj,ex,imp,both,pack,entries,lemma,request,use,apply,intro,mp,obtain,witness,via,sym,congr,cases,absurd} from '../../tools/calculus.mjs'
import {coprime as C,quotient as Q} from '../../tools/graphs.mjs'
import {divides as D,prime as Pr,either} from '../../tools/sequence.mjs'
import {factorLeft,factorRight,scaleDvd,cancelCoprime,unscaleDvd} from '../../tools/scaling.mjs'
import {dividesThrough} from '../../tools/euclid.mjs'
import {change,posMul,strict,zero,ne} from '../../tools/order.mjs'
import {primeNz,bound,primeC,nonzero} from '../../tools/prime.mjs'
import {pos,reverse,iff} from '../../tools/divisibility.mjs'
import {flipC} from '../../tools/coprime.mjs'
import {mulCancel} from '../../tools/mod-cancel.mjs'
import fs from 'node:fs'
const [p,r,d,k,q,u,v,n,a,t]=vars('sfP sfR sfD sfK sfQ sfU sfV sfN sfA sfT')
const product=mul(p,r),scaled=mul(p,d)
const cop=(d,noDvd)=>reverse(C(p,d),neg(D(p,d)),apply('nat_prime_coprime_iff_not_dvd',[p,d]),noDvd)
const nD=neg(D(p,d)),branch=ex(k,and(eq(d,mul(p,k)),D(k,r)))
const fromSmall=cancelCoprime(d,r,p,change(t=>D(d,t),product,mul(r,p),'ring','hyp'),flipC(p,d,cop(d,'hyp')))
const decomp=obtain(k,eq(mul(p,k),d),'hyp',witness(k,both(sym(),unscaleDvd(p,k,r,change(t=>D(t,product),d,mul(p,k),sym(),'hyp'),primeNz(p)))))
lemma('scope_sf_divisor_partition',[p,r,d],[Pr(p),D(d,product)],either(D(d,r),branch),cases(either(D(d,r),branch),D(p,d),intro(decomp),intro(absurd(mp(D(d,r),'hyp',fromSmall)))))
const quotProd=(n,d,q,assume)=>apply('mul_quotient_of_dvd',[d,n,q],[assume??'hyp','hyp'])
lemma('scope_sf_quot_product',[n,d,q],[Q(n,d,q)],iff(D(d,n),eq(mul(d,q),n)),both(intro(quotProd(n,d,q)),intro(witness(q,'hyp'))))
const dr=dividesThrough(d,r,product,'hyp',factorRight(p,r))
const dScaled=scaleDvd(p,d,r,'hyp')
const p0=quotProd(r,d,q),pu=quotProd(product,d,u,dr),pv=quotProd(product,scaled,v,dScaled)
const eqU=mulCancel(u,mul(p,q),d,via(mul(d,u),'ring',product,pu,mul(p,mul(d,q)),congr(t,mul(p,t),r,mul(d,q),sym(p0)),'ring'))
const scaledNZ=nonzero(scaled,posMul(p,d,pos(p,primeNz(p)),pos(d,'hyp')))
const eqV=mulCancel(v,q,scaled,via(mul(scaled,v),'ring',product,pv,mul(p,mul(d,q)),congr(t,mul(p,t),r,mul(d,q),sym(p0)),'ring'),scaledNZ)
lemma('scope_sf_scaled_quotients',[p,r,d,q,u,v],[Pr(p),neg(eq(d,0)),D(d,r),Q(r,d,q),Q(product,d,u),Q(product,scaled,v)],and(eq(u,mul(p,q)),eq(v,q)),both(eqU,eqV))
const nq=intro(mp(D(p,r),'hyp',dividesThrough(p,d,r)))
const nq2=intro(mp(D(p,r),'hyp',dividesThrough(p,q,r,'hyp',witness(d,via(mul(d,q),'ring',p0)))))
lemma('scope_sf_coprime_quotient',[p,r,d,q],[Pr(p),neg(D(p,r)),D(d,r),Q(r,d,q)],and(C(p,d),C(p,q)),both(cop(d,nq),cop(q,nq2)))
const ids=['scope_sf_divisor_partition','scope_sf_quot_product','scope_sf_scaled_quotients','scope_sf_coprime_quotient'];lemma('scope_sf_dirichlet_expansion_bundle',[],[],ids.map(n=>entries.get(n).formula).reduceRight((b,a)=>and(a,b)),pack(...ids.map(n=>use(n))))
const newProof=request('scope_sf_dirichlet_expansion_bundle')
const old=JSON.parse(fs.readFileSync('C:/Users/Med/peanlib/survey/finite-data/prime-set-power-product/scope_prime_set_power_product_finsupp/proof.json','utf8'))
const prefix=(proof,tag)=>{const script=proof[2],lib=script[0]==='library'?script[1]:[],body=script[0]==='library'?script[2]:script,names=new Set(lib.map(x=>x[0]));function walk(x){if(!Array.isArray(x))return x;if(x[0]==='use'&&names.has(x[1]))return ['use',tag+x[1],...x.slice(2).map(walk)];return x.map(walk)};return [...lib.map(([id,formula,s])=>[tag+id,formula,walk(s)]),[tag+'formula',proof[1],walk(body)]]}
const proof=['pa',and(old[1],newProof[1]),['library',[...prefix(old,'prev_'),...prefix(newProof,'sf_')],['both',['use','prev_formula'],['use','sf_formula']]]]
fs.mkdirSync('.work/arithfunc-squarefree-expansion-plan',{recursive:true});fs.writeFileSync('.work/arithfunc-squarefree-expansion-plan/plan.json',JSON.stringify(proof));fs.writeFileSync('.work/arithfunc-squarefree-expansion-plan/new-formula.json',JSON.stringify(newProof[1]));console.log('merged bytes',JSON.stringify(proof).length)

