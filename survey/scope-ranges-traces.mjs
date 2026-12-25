import '../tools/proofs.mjs'
import {entries,vars,v,s,add,eq,lt,le,neg,imp,impl,and,conj,all,every,ex,gens,intro,intros,mp,both,obtain,witness,sym,lemma,apply,use,have,invoke,spec,induct,request,cases,absurd} from '../tools/calculus.mjs'
import {refl,zero,plus,plusLt,weaken,change,convert,trans,ltLe,leLt,ne,conflict,strict,unsucc} from '../tools/order.mjs'
import {entry as E} from '../tools/sequence.mjs'
import {readEntry,sameEntry} from '../tools/entry.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {mkdirSync} from 'node:fs'
import {join,resolve} from 'node:path'
import assert from 'node:assert/strict'
const [a,b,c,d,n,i,j,x,y,z,p,q,u,w,ti,tx,ty,tz]=vars('prefixCode prefixStride widthCode widthStride length earlier later prefix width end prev width2 off1 off2 instIndex instPrefix instWidth instEnd')
const st=every([ti,tx,ty],impl(lt(ti,n),E(a,b,ti,tx),E(c,d,ti,ty),E(a,b,s(ti),add(tx,ty))))
const mem=j=>{const [i,x,y,z]=vars('blockIndex blockStart blockWidth laterStart');return every([i,x,y,z],impl(lt(i,j),E(a,b,i,x),E(c,d,i,y),E(a,b,j,z),le(add(x,y),z)))}
const P=j=>imp(le(j,n),mem(j))
const start=intro(gens([i,x,y,z],intros(4,absurd(conflict(i,0,'hyp',zero(i))))))
const nx=invoke([ti,tx,ty],[lt(ti,n),E(a,b,ti,tx),E(c,d,ti,ty)],E(a,b,s(ti),add(tx,ty)),[j,p,q])
const sameEnd=sameEntry(a,b,s(j),add(p,q),z,nx,'hyp')
const newPrefix=change(t=>E(a,b,t,x),i,j,'hyp','hyp')
const newWidth=change(t=>E(c,d,t,y),i,j,'hyp','hyp')
const px=sameEntry(a,b,j,x,p,newPrefix,'hyp')
const py=sameEntry(c,d,j,y,q,newWidth,'hyp')
const caseSame=change(t=>le(add(t,y),z),p,x,sym(px),change(t=>le(add(p,t),z),q,y,sym(py),change(t=>le(add(p,q),t),add(p,q),z,sameEnd,refl(add(p,q)))))
const prev=invoke([ti,tx,ty,tz],[lt(ti,j),E(a,b,ti,tx),E(c,d,ti,ty),E(a,b,j,tz)],le(add(tx,ty),tz),[i,x,y,p],[strict(i,j,unsucc(i,j,'hyp'),'hyp'),'hyp','hyp','hyp'],mp(le(j,n),'hyp',weaken(j,n)))
const caseOld=trans(add(x,y),p,z,prev,witness(q,sameEnd))
const advance=intro(gens([i,x,y,z],intros(4,obtain(p,E(a,b,j,p),readEntry(a,b,j),obtain(q,E(c,d,j,q),readEntry(c,d,j),cases(le(add(x,y),z),eq(i,j),caseSame,caseOld))))))
const [endIndex,outI,outX,outY,outZ]=vars('endIndex earlierIndex earlierStart earlierWidth laterStart')
const prefix=have(all(j,P(j)),induct(j,start,advance),invoke([ti,tx,ty,tz],[lt(ti,endIndex),E(a,b,ti,tx),E(c,d,ti,ty),E(a,b,endIndex,tz)],le(add(tx,ty),tz),[outI,outX,outY,outZ],[],mp(le(endIndex,n),spec(ti,P(ti),endIndex),'hyp')))
const args=[a,b,c,d,n,outI,endIndex,outX,outY,outZ],hs=[le(endIndex,n),lt(outI,endIndex),E(a,b,outI,outX),E(c,d,outI,outY),E(a,b,endIndex,outZ),st]
lemma('ranges_prefix_order',args,hs,le(add(outX,outY),outZ),prefix)
const smaller=ltLe(add(outX,u),add(outX,outY),outZ,convert(s(add(outX,u)),add(outX,outY),s(add(u,outX)),add(outY,outX),plusLt(u,outY,outX,outX,'hyp',refl(outX))),apply('ranges_prefix_order',args))
const full=ltLe(add(outX,u),outZ,add(outZ,w),smaller,witness(w))
lemma('ranges_prefix_disjoint',[...args,u,w],[...hs,lt(u,outY)],neg(eq(add(outX,u),add(outZ,w))),ne(add(outX,u),add(outZ,w),full))
const row=entries.get('ranges_prefix_disjoint'), append=entries.get('beta_append')
lemma('scope_ranges_disjoint',[],[],and(every(append.xs,impl(...append.hs,append.goal)),every(row.xs,impl(...row.hs,row.goal))),both(use('beta_append'),use('ranges_prefix_disjoint')))
const ids=['scope_ranges_disjoint']
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover([]);let failures=0
try{for(const id of ids.filter(k=>process.argv.length<4||process.argv.slice(3).includes(k))){const proof=request(id),task=[...proof.slice(0,2),'?'];const result=await worker.verify(task,proof);if(!result.ok){failures++;console.log(id,JSON.stringify(result.trial.issues.map(({reason,path})=>({reason,path}))));continue}const rec=saveResult(result,join(out,id));console.log(id,rec.arithmetic?.statement??'NEGATIVE ONLY')}}finally{await worker.close()}
assert.equal(failures,0)
