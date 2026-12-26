// Full arbitrary-list finite sum representation begins with the PA theorem
// beta_append. Every exported target bundles that theorem with its own
// arithmetic trace law so the host comparison can build negative-existential
// table codes for any finite Lean list without a choice axiom or witness oracle.
import '../tools/proofs.mjs'
import {entries,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,both,left,right,unpack,obtain,obtainAll,witness,via,sym,rw,lemma,apply,use,have,invoke,spec,induct,absurd,request} from '../tools/calculus.mjs'
import {refl,zero,trans,plus,weaken,change,convert,eqLE,succLe} from '../tools/order.mjs'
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
const [cu,du,cd,dd2,L2,I2,U2,D2,idx,u2,d2]=vars('upCode upStride downCode downStride length2 index2 up2 down2 instIndex2 instUp2 instDown2')
const pre=every([idx,u2,d2],impl(le(idx,L2),E(cu,du,idx,u2),E(cd,dd2,idx,d2),le(d2,u2)))
const pFinal=invoke([idx,u2,d2],[le(idx,L2),E(cu,du,idx,u2),E(cd,dd2,idx,d2)],le(d2,u2),[I2,U2,D2])
lemma('scope_dyck_nested_prefix',[cu,du,cd,dd2,L2,I2,U2,D2],[pre,le(I2,L2),E(cu,du,I2,U2),E(cd,dd2,I2,D2)],lt(D2,s(U2)),succLe(D2,U2,pFinal))
const ids=['beta_append','list_trace_offset','scope_dyck_nested_prefix']
const Formula=id=>{const r=entries.get(id);return every(r.xs,impl(...r.hs,r.goal))}
const id='scope_dyck_nested';lemma(id,[],[],conj(...ids.map(Formula)),both(use(ids[0]),both(use(ids[1]),use(ids[2]))))
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover([])
try{const proof=request(id),task=[...proof.slice(0,2),'?'];const result=await worker.verify(task,proof);if(!result.ok){console.log(JSON.stringify(result.trial.issues.map(({reason,path,goal})=>({reason,path,goal}))));process.exitCode=1}else{const rec=saveResult(result,join(out,id));console.log(id,rec.arithmetic?.statement??'NEGATIVE ONLY')}}finally{await worker.close()}
