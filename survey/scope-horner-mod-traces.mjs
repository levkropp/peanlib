// PA Horner-fold traces over arbitrary finite beta tables.  The common
// induction derives the invariant for all live trace indices; each bundled
// certificate also includes beta_append, used by the zero-axiom negative
// interpretation to construct a table for each concrete Lean list.
import '../tools/proofs.mjs'
import {entries,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,ex,gens,intro,intros,mp,both,left,right,unpack,obtain,witness,via,sym,rw,lemma,apply,use,have,invoke,spec,induct,request,replace} from '../tools/calculus.mjs'
import {refl,zero,plus,times,weaken,change,convert,plusLt,ltLe,posSucc} from '../tools/order.mjs'
import {entry as E} from '../tools/sequence.mjs'
import {modEq as M,remainder as R,quotient as Q} from '../tools/graphs.mjs'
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
const [b,p,q,m,r,y,z,d,t,u]=vars('base leftBase rightBase modulus residue leftRem rightRem digit tail quotient')
const H=(b,v,d)=>add(d,mul(b,v))
const mod=traceLaw('horner_trace_congruence',[p,q,m],[M(m,p,q)],[0,0],(z,d)=>[H(p,z[0],d),H(q,z[1],d)],z=>M(m,z[0],z[1]),use('nat_mod_eq_refl',m,0),(z,d,ih)=>apply('nat_mod_eq_add',[m,d,d,mul(p,z[0]),mul(q,z[1])],[use('nat_mod_eq_refl',m,d),apply('nat_mod_eq_mul',[m,p,q,z[0],z[1]],['hyp',ih])]))
const [a1,a2]=mod.end
const rend=[R(a1,m,y),R(a2,m,z)]
const fuel=apply('mod_eq_iff_remainders',[m,a1,a2,y,z])
const ordinary=mp(M(m,a1,a2),left(imp(eq(y,z),M(m,a1,a2)),fuel),apply('horner_trace_congruence',mod.xs))
const prem=mod.hs.slice(0,-1)
const source=apply('mod_eq_iff_remainders',[m,p,q,r,r])
lemma('horner_mod_general',[...mod.xs,r,y,z],[...prem,R(p,m,r),R(q,m,r),...rend],eq(y,z),mp(M(m,a1,a2),left(imp(eq(y,z),M(m,a1,a2)),fuel),apply('horner_trace_congruence',mod.xs,[...prem.map(()=> 'hyp'),mp(eq(r,r),right(imp(M(m,p,q),eq(r,r)),source),'rfl')])))
const specialized=apply('nat_mod_eq_symm',[m,q,p],[apply('nat_mod_mod_eq',[p,m,q])])
lemma('horner_mod_special',[...mod.xs,y,z],[...prem,R(p,m,q),...rend],eq(y,z),mp(M(m,a1,a2),left(imp(eq(y,z),M(m,a1,a2)),fuel),apply('horner_trace_congruence',mod.xs,[...prem.map(()=> 'hyp'),specialized])))
bundled('scope_horner_mod_general',['horner_mod_general'])
bundled('scope_horner_mod_eq',['horner_mod_special'])
bundled('scope_horner_mod',['horner_mod_special'])
const remSame=apply('nat_mod_eq_symm',[b,d,H(b,t,d)],[change(v=>M(b,v,d),add(mul(b,t),d),H(b,t,d),'ring',use('nat_mod_eq_modulus_mul_add',b,t,d))])
const remIff=apply('mod_eq_iff_remainders',[b,H(b,t,d),d,y,z])
lemma('scope_horner_mod_head',[b,d,t,y,z],[R(H(b,t,d),b,y),R(d,b,z)],eq(y,z),mp(M(b,H(b,t,d),d),left(imp(eq(y,z),M(b,H(b,t,d),d)),remIff),change(v=>M(b,v,d),add(mul(b,t),d),H(b,t,d),'ring',use('nat_mod_eq_modulus_mul_add',b,t,d))))
const divLaw=apply('division_quotient',[H(b,t,d),b,t,d],[both('hyp','ring')])
lemma('scope_horner_div_tail',[b,d,t,u],[lt(d,b),Q(H(b,t,d),b,u)],eq(u,t),apply('quotient_unique',[H(b,t,d),b,u,t],['hyp',divLaw]))
lemma('scope_horner_singleton',[b,d],[],eq(H(b,0,d),d),'ring')
const ids=['scope_horner_mod_general','scope_horner_mod_eq','scope_horner_mod','scope_horner_mod_head','scope_horner_div_tail','scope_horner_singleton']
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover([]);let failures=0
try{for(const id of ids.filter(k=>process.argv.length<4||process.argv.slice(3).includes(k))){const proof=request(id),task=[...proof.slice(0,2),'?'];const result=await worker.verify(task,proof);if(!result.ok){failures++;console.log(id,JSON.stringify(result.trial.issues.map(({reason,path})=>({reason,path}))));continue}const rec=saveResult(result,join(out,id));console.log(id,rec.arithmetic?.statement??'NEGATIVE ONLY')}}finally{await worker.close()}
assert.equal(failures,0)

