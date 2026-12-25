import '../tools/proofs.mjs'
import {entries,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,ex,gen,gens,intro,intros,mp,both,lemma,apply,use,request,witness,via,sym,rw,cases,absurd,have,invoke,spec,induct,obtain} from '../tools/calculus.mjs'
import {refl,zero,change,weaken,plus} from '../tools/order.mjs'
import {totient as T,quotient as Q} from '../tools/graphs.mjs'
import {coprimeCount as H} from '../tools/count-graph.mjs'
import {transportCount} from '../tools/totient-period.mjs'
import {countMono} from '../tools/totient.mjs'
import {upperQ} from '../tools/division.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {mkdirSync} from 'node:fs'
import {join,resolve} from 'node:path'
const [a,k,t,x,m,i,y,n,q,z]=vars('modulus start totient startCount multiple formalIndex formalCount width quotient endCount')
const S=m=>H(a,add(k,mul(a,m)),add(x,mul(t,m)))
const base=transportCount(a,k,x,add(k,mul(a,0)),add(x,mul(t,0)),'hyp')
const period=invoke([i,y],[H(a,i,y)],H(a,add(a,i),add(t,y)),[add(k,mul(a,m)),add(x,mul(t,m))],['hyp'],apply('coprime_count_period',[a,t]))
const advance=transportCount(a,add(a,add(k,mul(a,m))),add(t,add(x,mul(t,m))),add(k,mul(a,s(m))),add(x,mul(t,s(m))),period)
lemma('coprime_count_shift_multiple',[a,k,t,x],[T(a,t),H(a,k,x)],all(m,S(m)),induct(m,base,advance))
const end=spec(m,S(m),s(q),apply('coprime_count_shift_multiple',[a,k,t,x]))
const bound=weaken(n,mul(a,s(q)),upperQ(n,a,q))
const compare=plus(k,k,n,mul(a,s(q)),refl(k),bound)
lemma('coprime_count_shift_bound',[a,k,n,q,t,x,z],[lt(0,a),Q(n,a,q),T(a,t),H(a,k,x),H(a,add(k,n),z)],
  le(z,add(x,mul(t,s(q)))),countMono(a,add(k,n),add(k,mul(a,s(q))),z,add(x,mul(t,s(q))),compare,'hyp',end))
const ids=['coprime_count_total','totient_total','coprime_count_period','coprime_count_shift_multiple','coprime_count_shift_bound']
const form=id=>{const r=entries.get(id);return every(r.xs,impl(...r.hs,r.goal))}
function packAll(ps){return ps.length===1?ps[0]:both(ps[0],packAll(ps.slice(1)))}
lemma('scope_totient_interval',[],[],conj(...ids.map(form)),packAll(ids.map(x=>use(x))))
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover([])
try{const proof=request('scope_totient_interval'),result=await worker.verify([...proof.slice(0,2),'?'],proof);if(!result.ok){console.log(JSON.stringify({keys:Object.keys(result.trial),issues:result.trial.issues?.map(x=>({reason:x.reason,path:x.path,goal:x.goal?.toString().slice(0,250)})),error:result.trial.error}));process.exitCode=1}else{const rec=saveResult(result,join(out,'scope_totient_interval'));console.log(rec.arithmetic?.statement??'NEGATIVE ONLY')}}finally{await worker.close()}
