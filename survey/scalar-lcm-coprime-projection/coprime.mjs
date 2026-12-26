import '../../tools/proofs.mjs'
import {vars,mul,eq,neg,and,imp,all,every,intro,intros,gen,mp,both,lemma,request,apply,use,cases,entries} from '../../tools/calculus.mjs'
import {divides as dvd,prime as Pr} from '../../tools/sequence.mjs'
import {coprime as C} from '../../tools/graphs.mjs'
import {commonOne} from '../../tools/euclid.mjs'
import {primeNu,primeSplit} from '../../tools/prime.mjs'
import {flipC} from '../../tools/coprime.mjs'
import {prover,saveResult} from '../../tools/prover.mjs'
import {here} from '../../tools/environment.mjs'
const [a,b,c,p]=vars('a b c p')
const badB=mp(eq(p,1),primeNu(p,'hyp'),commonOne(a,b,p,'hyp','hyp','hyp'))
const badC=mp(eq(p,1),primeNu(p,'hyp'),commonOne(a,c,p,'hyp',primeSplit(p,b,c,'hyp','hyp'),'hyp'))
lemma('scope_coprime_product_right',[a,b,c],[C(a,b),C(a,c)],C(a,mul(b,c)),
 apply('coprime_of_no_common_prime',[a,mul(b,c)],[gen(p,intros(3,cases('bot',dvd(p,b),badB,badC)))]))
lemma('scope_coprime_product_left',[a,b,c],[C(a,c),C(b,c)],C(mul(a,b),c),
 flipC(c,mul(a,b),apply('scope_coprime_product_right',[c,a,b],[flipC(a,c),flipC(b,c)])))
const form=id=>{let r=entries.get(id);return every(r.xs,r.hs.reduceRight((z,h)=>imp(h,z),r.goal))}
lemma('scope_coprime_product_bundle',[],[],and(form('scope_coprime_product_right'),form('scope_coprime_product_left')),both(use('scope_coprime_product_right'),use('scope_coprime_product_left')))
const worker=prover([])
try{const req=request('scope_coprime_product_bundle');const r=await worker.verify([req[0],req[1],'?'],req);console.log(r.ok,r.kernel,JSON.stringify(r.trial?.issues?.slice(0,4).map(({claim,goal,path,reason})=>({claim,goal,path,reason}))));if(r.ok&&r.kernel)saveResult(r,here('.work/lcm-coprime-product/certificate'))}finally{await worker.close()}
