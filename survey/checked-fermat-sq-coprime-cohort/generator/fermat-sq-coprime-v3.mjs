import '../tools/proofs.mjs'
import {request,vars,add,mul,eq,neg,impl,and,all,every,gen,gens,intro,intros,mp,both,lemma,apply,use,have,invoke,cases} from '../tools/calculus.mjs'
import {divides as D,prime as Pr,either} from '../tools/sequence.mjs'
import {coprime as C} from '../tools/graphs.mjs'
import {mulDivides} from '../tools/scaling.mjs'
import {flipC} from '../tools/coprime.mjs'
import {forward} from '../tools/divisibility.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {resolve} from 'node:path'
const [r,s,p]=vars('r s p')
const R=mul(r,r),S=mul(s,s),T=add(R,S)
const primeContra=(a,b,h='hyp')=>mp(eq(p,1),apply('nat_prime_ne_one',[p]),apply('nat_eq_one_of_dvd_coprimes',[a,b,p],[h,'hyp','hyp']))
const notS=intro(primeContra(s,r))
const divS=apply('dvd_remove_left',[p,R,S],[mulDivides(p,r,r),'hyp'])
const noPrime=gen(p,intros(3,have(neg(D(p,s)),notS,mp(D(p,S),apply('nat_prime_not_dvd_mul',[p,s,s]),divS))))
lemma('fermat_sq_left',[r,s],[C(s,r)],C(T,r),apply('coprime_of_no_common_prime',[T,r],[noPrime]))
const squareSumCoprimeS=apply('fermat_sq_left',[s,r],['hyp'])
const prodGoal=mul(r,s)
const notProd=gen(p,intros(3,
 have(either(D(p,r),D(p,s)),forward(D(p,prodGoal),either(D(p,r),D(p,s)),apply('nat_prime_dvd_mul',[p,r,s])),
 cases('bot',D(p,r),primeContra(T,r,apply('fermat_sq_left',[r,s],[flipC(r,s)])),
 primeContra(T,s,undefined)))))
// Use the symmetric sum order by a checked arithmetic substitution.
import {change} from '../tools/order.mjs'
const Ssum=add(S,R)
const sumS=change(t=>C(t,s),Ssum,T,'ring',squareSumCoprimeS)
const prodProof=gen(p,intros(3,have(either(D(p,r),D(p,s)),forward(D(p,prodGoal),either(D(p,r),D(p,s)),apply('nat_prime_dvd_mul',[p,r,s])),
 cases('bot',D(p,r),primeContra(T,r,apply('fermat_sq_left',[r,s],[flipC(r,s)])),
 have(D(p,s),mp(neg(D(p,r)),'hyp','hyp'),primeContra(T,s,sumS))))))
lemma('fermat_sq_product',[r,s],[C(r,s)],C(T,prodGoal),apply('coprime_of_no_common_prime',[T,prodGoal],[prodProof]))
lemma('scope_fermat_sq_coprime',[],[],every([r,s],and(impl(C(s,r),C(T,r)),impl(C(r,s),C(T,prodGoal)))),gens([r,s],both(intro(apply('fermat_sq_left',[r,s])),intro(apply('fermat_sq_product',[r,s])))))
const proof=request('scope_fermat_sq_coprime'),task=['pa',proof[1],'?']
const worker=prover([]);try{console.log('bytes',JSON.stringify(proof).length);const now=Date.now(),r=process.argv.includes('--trial')?await worker.attempt(task,proof[2]):await worker.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log(JSON.stringify((r.trial.issues??[]).map(({goal,path,reason})=>({goal,path,reason}))));process.exitCode=1}else{if(r.kernel)saveResult(r,resolve(process.argv[2]));console.log('accepted',Date.now()-now,r.kernel)}}finally{await worker.close()}
