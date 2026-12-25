// Full arbitrary-list finite sum representation begins with the PA theorem
// beta_append. Every exported target bundles that theorem with its own
// arithmetic trace law so the host comparison can build negative-existential
// table codes for any finite Lean list without a choice axiom or witness oracle.
import '../tools/proofs.mjs'
import {entries,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,both,left,right,unpack,obtain,obtainAll,witness,via,sym,rw,lemma,apply,use,have,invoke,spec,induct,absurd,request} from '../tools/calculus.mjs'
import {refl,zero,trans,plus,weaken,change,convert,eqLE} from '../tools/order.mjs'
import {modEq as M,remainder as R,sub} from '../tools/graphs.mjs'
import {entry as E} from '../tools/sequence.mjs'
import {readEntry,sameEntry} from '../tools/entry.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {mkdirSync} from 'node:fs'
import {join,resolve} from 'node:path'
import assert from 'node:assert/strict'
const [a,b,c,d,n,k,z,i,j,x,y,p,q,h]=vars('valueCode stride inputCode inputStride length const end index j x y p q head')
const append=entries.get('beta_append'), appendFormula=every(append.xs,impl(...append.hs,append.goal))
function bundled(id,claim){const row=entries.get(claim);return lemma(id,[],[],and(appendFormula,every(row.xs,impl(...row.hs,row.goal))),both(use('beta_append'),use(claim)))}
const initial=E(a,b,0,0), end=E(a,b,n,z)
const stepConst=every([i,x],impl(lt(i,n),E(a,b,i,x),E(a,b,s(i),add(x,k))))
const at=i=>imp(le(i,n),E(a,b,i,mul(i,k)))
const keep=mp(le(i,n),'hyp',weaken(i,n))
const step=invoke([i,x],[lt(i,n),E(a,b,i,x)],E(a,b,s(i),add(x,k)),[i,mul(i,k)],['hyp',keep])
// Use distinct bound variables inside the invocation to avoid capturing i.
const [ii,xx]=vars('ii xx')
const stepC=invoke([ii,xx],[lt(ii,n),E(a,b,ii,xx)],E(a,b,s(ii),add(xx,k)),[i,mul(i,k)],['hyp',keep])
const start= intro(change(t=>E(a,b,0,t),0,mul(0,k),'ring','hyp'))
const advance=intro(change(t=>E(a,b,s(i),t),add(mul(i,k),k),mul(s(i),k),'ring',stepC))
const attained=have(all(i,at(i)),induct(i,start,advance),sameEntry(a,b,n,z,mul(n,k),'hyp',invoke([ii],[le(ii,n)],E(a,b,ii,mul(ii,k)),[n],[refl(n)])))
lemma('list_trace_constant',[a,b,n,k,z],[initial,end,stepConst],eq(z,mul(n,k)),attained)
bundled('scope_list_sum_const','list_trace_constant')
const stepInput=every([i,x,y],impl(lt(i,n),E(a,b,i,x),E(c,d,i,y),E(a,b,s(i),add(x,y))))
const positive=every([i,y],impl(lt(i,n),E(c,d,i,y),le(1,y)))
const progress=i=>imp(le(i,n),all(x,imp(E(a,b,i,x),le(i,x))))
const startPos=intro(gen(x,intro(zero(x))))
const partial=invoke([xx],[E(a,b,i,xx)],le(i,xx),[p],['hyp'],mp(le(i,n),'hyp',weaken(i,n)))
const stepP=invoke([ii,xx,y],[lt(ii,n),E(a,b,ii,xx),E(c,d,ii,y)],E(a,b,s(ii),add(xx,y)),[i,p,q])
const plusP=invoke([ii,y],[lt(ii,n),E(c,d,ii,y)],le(1,y),[i,q])
const nextBound=convert(s(i),add(p,q),add(i,1),add(p,q),plus(i,p,1,q,partial,plusP))
const stepPos=intro(gen(x,intro(obtain(p,E(a,b,i,p),readEntry(a,b,i),obtain(q,E(c,d,i,q),readEntry(c,d,i),
  change(t=>le(s(i),t),add(p,q),x,sameEntry(a,b,s(i),add(p,q),x,stepP,'hyp'),nextBound))))))
lemma('list_trace_positive',[a,b,c,d,n,z],[initial,end,stepInput,positive],le(n,z),
  have(all(i,progress(i)),induct(i,startPos,stepPos),invoke([xx],[E(a,b,n,xx)],le(n,xx),[z],['hyp'],mp(le(n,n),spec(ii,progress(ii),n),refl(n)))))
bundled('scope_list_length_sum','list_trace_positive')
const [aa,bb,cc,dd,nn,hh,ss,tt,mm,rr,ssr,uu,vv,ww,yy,zz]=vars('aa bb cc dd length init out1 out2 modulus rem1 rem2 u v w y z')
// Both traces see the same next entry. Offset preservation is proved by PA
// induction, then specialized to equality, a lower bound, or subtraction.
const sameStep=every([i,x,y],impl(lt(i,nn),E(aa,bb,i,x),E(cc,dd,i,y),ex(p,and(E(aa,bb,s(i),add(x,p)),E(cc,dd,s(i),add(y,p))))))
const common=[E(aa,bb,0,hh),E(cc,dd,0,0),E(aa,bb,nn,ss),E(cc,dd,nn,tt),sameStep]
const offsetAt=i=>imp(le(i,nn),every([x,y],impl(E(aa,bb,i,x),E(cc,dd,i,y),eq(x,add(hh,y)))))
const baseOffset=intro(gens([x,y],intros(2,via(hh,sameEntry(aa,bb,0,x,hh),add(hh,0),'ring',change(t=>eq(add(hh,0),add(hh,t)),0,y,sym(sameEntry(cc,dd,0,y,0)),'rfl')))))
const ihOffset=invoke([xx,yy],[E(aa,bb,i,xx),E(cc,dd,i,yy)],eq(xx,add(hh,yy)),[uu,vv],[],mp(le(i,nn),'hyp',weaken(i,nn)))
const sameAt=invoke([ii,xx,yy],[lt(ii,nn),E(aa,bb,ii,xx),E(cc,dd,ii,yy)],ex(p,and(E(aa,bb,s(ii),add(xx,p)),E(cc,dd,s(ii),add(yy,p)))),[i,uu,vv])
const stepParts=[E(aa,bb,s(i),add(uu,p)),E(cc,dd,s(i),add(vv,p))]
const stepEq=via(add(uu,p),sameEntry(aa,bb,s(i),x,add(uu,p)),add(add(hh,vv),p),rw(uu,add(hh,vv),ihOffset),add(hh,add(vv,p)),'ring',rw(add(vv,p),y,sameEntry(cc,dd,s(i),add(vv,p),y)))
const offsetStep=intro(gens([x,y],intros(2,obtain(uu,E(aa,bb,i,uu),readEntry(aa,bb,i),obtain(vv,E(cc,dd,i,vv),readEntry(cc,dd,i),obtain(p,and(...stepParts),sameAt,unpack(stepParts,'hyp',stepEq)))))))
const offsetProof=have(all(i,offsetAt(i)),induct(i,baseOffset,offsetStep),invoke([xx,yy],[E(aa,bb,nn,xx),E(cc,dd,nn,yy)],eq(xx,add(hh,yy)),[ss,tt],[],mp(le(nn,nn),spec(ii,offsetAt(ii),nn),refl(nn))))
const offsetArgs=[aa,bb,cc,dd,nn,hh,ss,tt]
lemma('list_trace_offset',offsetArgs,common,eq(ss,add(hh,tt)),offsetProof)
bundled('scope_list_head_tail_sum','list_trace_offset')
const off=apply('list_trace_offset',offsetArgs)
lemma('list_trace_head_le',offsetArgs,common,le(hh,ss),witness(tt,sym(off)))
bundled('scope_list_head_le_sum','list_trace_head_le')
lemma('list_trace_tail_sub',offsetArgs,common,sub(ss,hh,tt),both(intro(sym(off)),intro(mp(eq(add(hh,tt),add(hh,0)),use('add_left_cancel',tt,0,hh),via(ss,sym(off),hh,eqLE(ss,hh,'hyp',witness(tt,sym(off))),sym(use('add_zero',hh)))))))
// The tail subtraction result is expressed as a graph so no host subtraction
// simplifier is trusted. Use uniqueness to handle the zero branch.
bundled('scope_list_tail_sum','list_trace_tail_sub')
for(const [tag,op,start] of [['sum',add,0],['prod',mul,1]]){
  const stepLaw=every([i,x,y],impl(lt(i,nn),E(aa,bb,i,x),E(cc,dd,i,y),exists([p,q],conj(R(p,mm,q),E(aa,bb,s(i),op(x,p)),E(cc,dd,s(i),op(y,q))))))
  const pAt=i=>imp(le(i,nn),every([x,y],impl(E(aa,bb,i,x),E(cc,dd,i,y),M(mm,x,y))))
  const base=intro(gens([x,y],intros(2,change(t=>M(mm,t,y),start,x,sym(sameEntry(aa,bb,0,x,start)),change(t=>M(mm,start,t),start,y,sym(sameEntry(cc,dd,0,y,start)),use('nat_mod_eq_refl',mm,start))))))
  const ih=invoke([xx,yy],[E(aa,bb,i,xx),E(cc,dd,i,yy)],M(mm,xx,yy),[uu,vv],[],mp(le(i,nn),'hyp',weaken(i,nn)))
  const parts=[R(p,mm,q),E(aa,bb,s(i),op(uu,p)),E(cc,dd,s(i),op(vv,q))]
  const getStep=invoke([ii,xx,yy],[lt(ii,nn),E(aa,bb,ii,xx),E(cc,dd,ii,yy)],exists([p,q],conj(R(p,mm,q),E(aa,bb,s(ii),op(xx,p)),E(cc,dd,s(ii),op(yy,q)))),[i,uu,vv])
  const input=apply('nat_mod_eq_symm',[mm,q,p],[apply('nat_mod_mod_eq',[p,mm,q])])
  const combine=apply('nat_mod_eq_'+(tag==='sum'?'add':'mul'),[mm,uu,vv,p,q],[ih,input])
  const next=change(t=>M(mm,t,y),op(uu,p),x,sameEntry(aa,bb,s(i),op(uu,p),x),change(t=>M(mm,op(uu,p),t),op(vv,q),y,sameEntry(cc,dd,s(i),op(vv,q),y),combine))
  const advance=intro(gens([x,y],intros(2,obtain(uu,E(aa,bb,i,uu),readEntry(aa,bb,i),obtain(vv,E(cc,dd,i,vv),readEntry(cc,dd,i),obtainAll([p,q],conj(...parts),getStep,unpack(parts,'hyp',next)))))))
  const result=have(all(i,pAt(i)),induct(i,base,advance),invoke([xx,yy],[E(aa,bb,nn,xx),E(cc,dd,nn,yy)],M(mm,xx,yy),[ss,tt],[],mp(le(nn,nn),spec(ii,pAt(ii),nn),refl(nn))))
  const args=[aa,bb,cc,dd,nn,mm,ss,tt],prem=[E(aa,bb,0,start),E(cc,dd,0,start),E(aa,bb,nn,ss),E(cc,dd,nn,tt),stepLaw]
  lemma('list_trace_'+tag+'_modeq',args,prem,M(mm,ss,tt),result)
  const iffRem=apply('mod_eq_iff_remainders',[mm,ss,tt,rr,ssr])
  lemma('list_trace_'+tag+'_mod',[...args,rr,ssr],[...prem,R(ss,mm,rr),R(tt,mm,ssr)],eq(rr,ssr),mp(M(mm,ss,tt),left(imp(eq(rr,ssr),M(mm,ss,tt)),iffRem),apply('list_trace_'+tag+'_modeq',args)))
  bundled('scope_list_'+tag+'_mod','list_trace_'+tag+'_mod')
}
const ids=['scope_list_sum_const','scope_list_length_sum','scope_list_head_tail_sum','scope_list_head_le_sum','scope_list_tail_sum','scope_list_sum_mod','scope_list_prod_mod']
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover([]);let failures=0
try{for(const id of ids.filter(k=>process.argv.length<4||process.argv.slice(3).includes(k))){const proof=request(id),task=[...proof.slice(0,2),'?'];const result=await worker.verify(task,proof);if(!result.ok){failures++;console.log(id,JSON.stringify(result.trial.issues.map(({reason,path})=>({reason,path}))));continue}const rec=saveResult(result,join(out,id));console.log(id,rec.arithmetic?.statement??'NEGATIVE ONLY')}}finally{await worker.close()}
assert.equal(failures,0)



