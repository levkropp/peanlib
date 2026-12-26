import '../../tools/proofs.mjs'
import {vars,add,eq,lt,imp,and,conj,every,all,impl,gen,gens,intro,intros,mp,both,lemma,request,use,via,sym,invoke,entries} from '../../tools/calculus.mjs'
import {entry as E} from '../../tools/sequence.mjs'
import {sameEntry} from '../../tools/entry.mjs'
import {prover,saveResult} from '../../tools/prover.mjs'
import {here} from '../../tools/environment.mjs'
const [a,b,c,d,n,v,i,x,y,j]=vars('first stride second stride2 length digit index left right bound')
const constant=(a,b)=>all(j,imp(lt(j,n),E(a,b,j,v)))
const first=invoke([j],[lt(j,n)],E(a,b,j,v),[i])
const second=invoke([j],[lt(j,n)],E(c,d,j,v),[i])
const claim=every([i,x,y],impl(lt(i,n),E(a,b,i,x),E(c,d,i,y),eq(x,y)))
lemma('digit_constant_tables_match',[a,b,c,d,n,v],[constant(a,b),constant(c,d)],claim,
 gens([i,x,y],intros(3,via(v,sameEntry(a,b,i,x,v,'hyp',first),sym(sameEntry(c,d,i,y,v,'hyp',second))))))
const formula=id=>{const r=entries.get(id);return every(r.xs,impl(...r.hs,r.goal))}
lemma('scope_digits_constant_tables_match',[],[],and(formula('beta_append'),formula('digit_constant_tables_match')),both(use('beta_append'),use('digit_constant_tables_match')))
const worker=prover([])
try{const req=request('scope_digits_constant_tables_match'),t=[req[0],req[1],'?'];const r=await worker.verify(t,req);console.log(r.ok,r.kernel,JSON.stringify(r.trial?.issues?.slice(0,1).map(e=>({reason:e.reason,path:e.path}))));if(r.ok&&r.kernel)saveResult(r,here('.work/digits-base/certificate'))}finally{await worker.close()}
