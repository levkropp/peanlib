// PA Horner-fold traces over arbitrary finite beta tables.  The common
// induction derives the invariant for all live trace indices; each bundled
// certificate also includes beta_append, used by the zero-axiom negative
// interpretation to construct a table for each concrete Lean list.
import '../tools/proofs.mjs'
import {entries,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,ex,gens,intro,intros,mp,both,unpack,obtain,witness,via,sym,rw,lemma,apply,use,have,invoke,spec,induct,request,replace} from '../tools/calculus.mjs'
import {refl,zero,plus,times,weaken,change,convert,plusLt,ltLe,posSucc} from '../tools/order.mjs'
import {entry as E} from '../tools/sequence.mjs'
import {readEntry,sameEntry} from '../tools/entry.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {mkdirSync} from 'node:fs'
import {join,resolve} from 'node:path'
import assert from 'node:assert/strict'
const append=entries.get('beta_append'),appendFormula=every(append.xs,impl(...append.hs,append.goal))
const formula=id=>{const r=entries.get(id);return every(r.xs,impl(...r.hs,r.goal))}
function bundled(id,claims){function pack(ps){return ps.length===1?ps[0]:both(ps[0],pack(ps.slice(1)))}return lemma(id,[],[],conj(appendFormula,...claims.map(formula)),pack([use('beta_append'),...claims.map(k=>use(k))]))}
// Generate a genuine finite induction for any fixed natural-valued trace
// invariant.  JS selects only formula/proof templates, never arithmetic truth.
function traceLaw(id,params,extra,starts,next,inv,initialProof,stepProof,guards=()=>[]){
 const k=starts.length,codes=Array.from({length:k},(_,j)=>vars('code'+j+' stride'+j)),n=v('length'),i=v('index'),d=v('digit'),cur=Array.from({length:k},(_,j)=>v('current'+j)),old=Array.from({length:k},(_,j)=>v('previous'+j)),end=Array.from({length:k},(_,j)=>v('end'+j))
 const ii=v('instIndex'),xx=Array.from({length:k},(_,j)=>v('inst'+j)),en=(j,t,z)=>E(...codes[j],t,z)
 const es=(t,zs)=>zs.map((x,j)=>en(j,t,x))
 const transition=(i,zs,d)=>[...guards(d),...es(s(i),next(zs,d))]
 const stepLaw=every([i,...cur],impl(lt(i,n),...es(i,cur),ex(d,conj(...transition(i,cur,d)))))
 const P=i=>imp(le(i,n),every(cur,impl(...es(i,cur),inv(cur))))
 const specialize=(index,values,proof)=>invoke(xx,es(index,xx),inv(xx),values,[],proof)
 function rewriteInvariant(from,to,at,proof){const vals=[...from];for(let j=0;j<k;j++){const start=vals[j],dest=to[j],p=Array.from(vals);proof=change(t=>{const r=[...p];r[j]=t;return inv(r)},start,dest,sameEntry(...codes[j],at,start,dest),proof);vals[j]=dest}return proof}
 const base=intro(gens(cur,intros(k,rewriteInvariant(starts,cur,0,initialProof))))
 const ih=specialize(i,old,mp(le(i,n),'hyp',weaken(i,n)))
 const nextVals=next(old,d),parts=transition(i,old,d)
 const stepped=rewriteInvariant(nextVals,cur,s(i),stepProof(old,d,ih))
 const selected=invoke([ii,...xx],[lt(ii,n),...es(ii,xx)],ex(d,conj(...transition(ii,xx,d))),[i,...old])
 let step=obtain(d,conj(...parts),selected,unpack(parts,'hyp',stepped))
 for(let j=k-1;j>=0;j--)step=obtain(old[j],en(j,i,old[j]),readEntry(...codes[j],i),step)
 const advance=intro(gens(cur,intros(k,step)))
 const claim=have(all(i,P(i)),induct(i,base,advance),specialize(n,end,mp(le(n,n),spec(ii,P(ii),n),refl(n))))
 const xs=[...codes.flat(),n,...params,...end],hs=[...es(0,starts),...es(n,end),stepLaw,...extra]
 lemma(id,xs,hs,inv(end),claim)
 return {id,xs,hs,end,params,codes,n}
}
const [b,t,p,q,m]=vars('base tail leftBase rightBase scale')
const H=(b,v,d)=>add(d,mul(b,v)), eq2=z=>eq(z[0],z[1]),le2=z=>le(z[0],z[1])
const affine=traceLaw('horner_trace_affine',[b,t],[],[t,0,1],(z,d)=>[H(b,z[0],d),H(b,z[1],d),mul(z[2],b)],z=>eq(z[0],add(z[1],mul(z[2],t))),'ring', (z,d,ih)=>rw(z[0],add(z[1],mul(z[2],t)),ih,'ring'))
bundled('scope_horner_append',['horner_trace_affine'])
bundled('scope_horner_reverse_cons',['horner_trace_affine'])
const affArgs=affine.xs.map(x=>x===t?0:x),affHs=affine.hs.map(x=>replace(x,new Map([[t,0]]))),affEnd=affine.end
lemma('horner_trace_zero_offset',affine.xs.filter(x=>x!==t),affHs,eq(affEnd[0],affEnd[1]),via(add(affEnd[1],mul(affEnd[2],0)),apply('horner_trace_affine',affArgs),'ring'))
bundled('scope_horner_append_zero',['horner_trace_zero_offset'])
bundled('scope_horner_reverse_zero',['horner_trace_zero_offset'])
traceLaw('horner_trace_zero',[b],[],[0],(z,d)=>[H(b,z[0],d)],z=>eq(z[0],0),'rfl',(z,d,ih)=>rw(d,0,'hyp',rw(z[0],0,ih,'ring')),d=>[eq(d,0)])
bundled('scope_horner_replicate_zero',['horner_trace_zero'])
bundled('scope_horner_append_replicate_zero',['horner_trace_zero','horner_trace_zero_offset'])
traceLaw('horner_trace_one',[],[],[0,0],(z,d)=>[H(1,z[0],d),add(d,z[1])],eq2,'rfl',(z,d,ih)=>rw(z[0],z[1],ih,'ring'))
bundled('scope_horner_one',['horner_trace_one'])
traceLaw('horner_trace_monotone',[p,q],[le(p,q)],[0,0],(z,d)=>[H(p,z[0],d),H(q,z[1],d)],le2,refl(0),(z,d,ih)=>plus(d,d,mul(p,z[0]),mul(q,z[1]),refl(d),times(p,q,z[0],z[1],'hyp',ih)))
bundled('scope_horner_monotone',['horner_trace_monotone'])
traceLaw('horner_trace_sum_bound',[b],[le(1,b)],[0,0],(z,d)=>[add(d,z[0]),H(b,z[1],d)],le2,refl(0),(z,d,ih)=>plus(d,d,z[0],mul(b,z[1]),refl(d),convert(z[0],mul(b,z[1]),mul(1,z[0]),mul(b,z[1]),times(1,b,z[0],z[1],'hyp',ih))))
bundled('scope_horner_sum_bound',['horner_trace_sum_bound'])
traceLaw('horner_trace_scale',[b,m],[],[0,0],(z,d)=>[H(b,z[0],d),H(b,z[1],mul(m,d))],z=>eq(z[1],mul(m,z[0])),'ring',(z,d,ih)=>rw(z[1],mul(m,z[0]),ih,'ring'))
bundled('scope_horner_scale',['horner_trace_scale'])
traceLaw('horner_trace_bound',[b],[],[0,1],(z,d)=>[H(b,z[0],d),mul(z[1],b)],z=>lt(z[0],z[1]),posSucc(0),(z,d,ih)=>ltLe(H(b,z[0],d),mul(s(z[0]),b),mul(z[1],b),convert(s(H(b,z[0],d)),mul(s(z[0]),b),s(add(d,mul(b,z[0]))),add(b,mul(b,z[0])),plusLt(d,b,mul(b,z[0]),mul(b,z[0]),'hyp',refl(mul(b,z[0])))),times(s(z[0]),z[1],b,b,ih,refl(b))),d=>[lt(d,b)])
bundled('scope_horner_bound',['horner_trace_bound'])
bundled('scope_horner_bound_prime',['horner_trace_bound'])
const ids=['scope_horner_append','scope_horner_append_zero','scope_horner_replicate_zero','scope_horner_append_replicate_zero','scope_horner_reverse_cons','scope_horner_reverse_zero','scope_horner_one','scope_horner_monotone','scope_horner_sum_bound','scope_horner_scale','scope_horner_bound','scope_horner_bound_prime']
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover([]);let failures=0
try{for(const id of ids.filter(k=>process.argv.length<4||process.argv.slice(3).includes(k))){const proof=request(id),task=[...proof.slice(0,2),'?'];const result=await worker.verify(task,proof);if(!result.ok){failures++;console.log(id,JSON.stringify(result.trial.issues.map(({reason,path})=>({reason,path}))));continue}const rec=saveResult(result,join(out,id));console.log(id,rec.arithmetic?.statement??'NEGATIVE ONLY')}}finally{await worker.close()}
assert.equal(failures,0)

