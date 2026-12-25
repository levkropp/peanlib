import '../tools/proofs.mjs'
import {entries,vars,v,s,add,mul,eq,lt,le,imp,impl,conj,all,every,gen,gens,intro,intros,mp,both,lemma,apply,use,request,witness,via,sym,rw,have,invoke,spec,induct,obtain} from '../tools/calculus.mjs'
import {refl,zero,change,weaken,posSucc} from '../tools/order.mjs'
import {entry as E} from '../tools/sequence.mjs'
import {quotient as Q} from '../tools/graphs.mjs'
import {readEntry,sameEntry} from '../tools/entry.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {mkdirSync} from 'node:fs'
import {join,resolve} from 'node:path'
const [a,b,L,n,end,i,x,p,ti,tx,j]=vars('code stride length index finalCount index2 prefix previous formalI formalPrefix lemmaI')
const step=every([ti,tx],impl(lt(ti,L),E(a,b,ti,tx),E(a,b,s(ti),add(tx,ti))))
const S=i=>imp(le(s(i),L),all(x,imp(E(a,b,s(i),x),eq(mul(x,2),mul(s(i),i)))))
const at=(i,x,ds=[])=>invoke([ti,tx],[lt(ti,L),E(a,b,ti,tx)],E(a,b,s(ti),add(tx,ti)),[i,x],ds)
const first=at(0,0)
const base=intro(gen(x,intro(rw(x,0,sameEntry(a,b,1,x,0,'hyp',change(t=>E(a,b,1,t),add(0,0),0,'ring',first)),'ring'))))
const ih=invoke([tx],[E(a,b,s(i),tx)],eq(mul(tx,2),mul(s(i),i)),[p],['hyp'],mp(le(s(i),L),'hyp',weaken(s(i),L)))
const now=at(s(i),p)
const e=sameEntry(a,b,s(s(i)),x,add(p,s(i)),'hyp',now)
const result=rw(x,add(p,s(i)),e,via(add(mul(p,2),mul(s(i),2)),'ring',rw(mul(p,2),mul(s(i),i),ih,'ring')))
const advance=intro(gen(x,intro(obtain(p,E(a,b,s(i),p),readEntry(a,b,s(i)),result))))
const goal=have(all(i,S(i)),induct(i,base,advance),invoke([tx],[E(a,b,s(n),tx)],eq(mul(tx,2),mul(s(n),n)),[end],['hyp'],mp(le(s(n),L),spec(j,S(j),n))))
lemma('gauss_prefix_double',[a,b,L,n,end],[E(a,b,0,0),E(a,b,s(n),end),le(s(n),L),step],eq(mul(end,2),mul(s(n),n)),goal)
lemma('gauss_prefix_quotient',[n,end],[eq(mul(end,2),mul(s(n),n))],Q(mul(s(n),n),2,end),
  apply('division_quotient',[mul(s(n),n),2,end,0],[both(witness(1,'ring'),via(mul(end,2),'ring','hyp'))]))
const ids=['beta_append','gauss_prefix_double','gauss_prefix_quotient']
const form=id=>{const r=entries.get(id);return every(r.xs,impl(...r.hs,r.goal))}
function packAll(ps){return ps.length===1?ps[0]:both(ps[0],packAll(ps.slice(1)))}
lemma('scope_range_gauss',[],[],conj(...ids.map(form)),packAll(ids.map(x=>use(x))))
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover([])
try{const proof=request('scope_range_gauss'),result=await worker.verify([...proof.slice(0,2),'?'],proof);if(!result.ok){console.log(JSON.stringify({keys:Object.keys(result.trial),issues:result.trial.issues?.map(x=>({reason:x.reason,path:x.path,goal:x.goal?.toString().slice(0,250)})),error:result.trial.error}));process.exitCode=1}else{const rec=saveResult(result,join(out,'scope_range_gauss'));console.log(rec.arithmetic?.statement??'NEGATIVE ONLY')}}finally{await worker.close()}
