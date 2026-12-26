import '../../tools/proofs.mjs'
import {vars,mul,eq,witness,via,sym,congr,lemma,request} from '../../tools/calculus.mjs'
import {divides as dvd} from '../../tools/sequence.mjs'
import {coprime as C} from '../../tools/graphs.mjs'
import {change} from '../../tools/order.mjs'
import {factor} from '../../tools/divisibility.mjs'
import {cancelCoprime} from '../../tools/scaling.mjs'
import {prover,saveResult} from '../../tools/prover.mjs'
import {here} from '../../tools/environment.mjs'
const [a,b,n,q,r,t]=vars('a b n q r t')
const aq=cancelCoprime(a,q,b,change(x=>dvd(a,x),n,mul(q,b),via(mul(b,q),sym(),'ring'),'hyp'),'hyp')
lemma('scope_coprime_pair_dvd_product',[a,b,n],[C(a,b),dvd(a,n),dvd(b,n)],dvd(mul(a,b),n),
 factor(b,n,q,factor(a,q,r,witness(r,via(mul(b,mul(a,r)),'ring',mul(b,q),congr(t,mul(b,t),mul(a,r),q),'hyp')),aq)))
const worker=prover([])
try{const req=request('scope_coprime_pair_dvd_product');const r=await worker.verify([req[0],req[1],'?'],req);console.log(r.ok,r.kernel,JSON.stringify(r.trial?.issues?.slice(0,4).map(({claim,goal,path,reason})=>({claim,goal,path,reason}))));if(r.ok&&r.kernel)saveResult(r,here('.work/lcm-part-dvd/certificate'))}finally{await worker.close()}
