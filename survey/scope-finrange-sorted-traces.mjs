import '../tools/proofs.mjs'
import {entries,vars,v,s,add,eq,lt,le,neg,imp,impl,and,all,every,ex,gens,intro,intros,mp,both,left,right,obtain,witness,sym,lemma,apply,use,have,invoke,spec,induct,request,cases,absurd} from '../tools/calculus.mjs'
import {refl,zero,fromEq,weaken,change,convert,trans,ltLe,leLt,ne,conflict,strict,unsucc,notLt} from '../tools/order.mjs'
import {entry as E} from '../tools/sequence.mjs'
import {readEntry,sameEntry} from '../tools/entry.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {mkdirSync} from 'node:fs'
import {join,resolve} from 'node:path'
import assert from 'node:assert/strict'
const [a,b,n,t,i,x,z,j,y]=vars('code stride length target index value end instIndex instValue')
const stepC=every([j,y],impl(lt(j,n),E(a,b,j,y),and(imp(eq(j,t),E(a,b,s(j),s(y))),imp(neg(eq(j,t)),E(a,b,s(j),y)))))
const C=i=>and(imp(lt(t,i),E(a,b,i,1)),imp(le(i,t),E(a,b,i,0)))
const PC=i=>imp(le(i,n),C(i))
const cbase=intro(both(intro(absurd(conflict(t,0,'hyp',zero(t)))),intro('hyp')))
const chi=mp(le(i,n),'hyp',weaken(i,n))
const cOne=h=>mp(lt(t,i),left(imp(le(i,t),E(a,b,i,0)),chi),h)
const cZero=h=>mp(le(i,t),right(imp(lt(t,i),E(a,b,i,1)),chi),h)
const cstep=(x,p)=>invoke([j,y],[lt(j,n),E(a,b,j,y)],and(imp(eq(j,t),E(a,b,s(j),s(y))),imp(neg(eq(j,t)),E(a,b,s(j),y))),[i,x],['hyp',p])
const cInc=(x,p,h)=>mp(eq(i,t),left(imp(neg(eq(i,t)),E(a,b,s(i),x)),cstep(x,p)),h)
const cStay=(x,p,h)=>mp(neg(eq(i,t)),right(imp(eq(i,t),E(a,b,s(i),s(x))),cstep(x,p)),h)
const cEqBranch=cInc(0,cZero(fromEq(i,t)),'hyp')
const cLtBranch=cStay(1,cOne(strict(t,i,unsucc(t,i,'hyp'),intro(mp(eq(i,t),'hyp',sym())))),'hyp')
const cadvance=intro(both(intro(cases(E(a,b,s(i),1),eq(i,t),cEqBranch,cLtBranch)),intro(cStay(0,cZero(weaken(i,t,'hyp')),ne(i,t,'hyp')))))
const atC=have(all(i,PC(i)),induct(i,cbase,cadvance),sameEntry(a,b,n,z,1,'hyp',mp(lt(t,n),left(imp(le(n,t),E(a,b,n,0)),mp(le(n,n),spec(j,PC(j),n),refl(n))),'hyp')))
lemma('finrange_count_trace',[a,b,n,t,z],[lt(t,n),E(a,b,0,0),E(a,b,n,z),stepC],eq(z,1),atC)
const stepI=every([j,y],impl(lt(j,n),E(a,b,j,y),and(imp(lt(j,t),E(a,b,s(j),s(y))),imp(le(t,j),E(a,b,s(j),y)))))
const I=i=>and(imp(le(i,t),E(a,b,i,i)),imp(lt(t,i),E(a,b,i,t)))
const PI=i=>imp(le(i,n),I(i))
const ibase=intro(both(intro('hyp'),intro(absurd(conflict(t,0,'hyp',zero(t))))))
const ihi=mp(le(i,n),'hyp',weaken(i,n))
const iLo=h=>mp(le(i,t),left(imp(lt(t,i),E(a,b,i,t)),ihi),h)
const iHi=h=>mp(lt(t,i),right(imp(le(i,t),E(a,b,i,i)),ihi),h)
const istep=(x,p)=>invoke([j,y],[lt(j,n),E(a,b,j,y)],and(imp(lt(j,t),E(a,b,s(j),s(y))),imp(le(t,j),E(a,b,s(j),y))),[i,x],['hyp',p])
const iInc=(x,p,h)=>mp(lt(i,t),left(imp(le(t,i),E(a,b,s(i),x)),istep(x,p)),h)
const iStay=(x,p,h)=>mp(le(t,i),right(imp(lt(i,t),E(a,b,s(i),s(x))),istep(x,p)),h)
const ieq=iStay(t,change(w=>E(a,b,i,w),i,t,'hyp',iLo(fromEq(i,t))),fromEq(t,i,sym()))
const ilt=iStay(t,iHi(strict(t,i,unsucc(t,i,'hyp'),intro(mp(eq(i,t),'hyp',sym())))),unsucc(t,i,'hyp'))
const iadvance=intro(both(intro(iInc(i,iLo(weaken(i,t,'hyp')),'hyp')),intro(cases(E(a,b,s(i),t),eq(i,t),ieq,ilt))))
const atI=have(all(i,PI(i)),induct(i,ibase,iadvance),sameEntry(a,b,n,z,t,'hyp',mp(lt(t,n),right(imp(le(n,t),E(a,b,n,n)),mp(le(n,n),spec(j,PI(j),n),refl(n))),'hyp')))
lemma('finrange_idx_trace',[a,b,n,t,z],[lt(t,n),E(a,b,0,0),E(a,b,n,z),stepI],eq(z,t),atI)

const [ii,jj,xx,yy,idx]=vars('leftIndex rightIndex leftVal rightVal inductionIndex')
const enumStep=every([j,y],impl(lt(j,n),E(a,b,j,y),E(a,b,s(j),s(y))))
const PE=i=>imp(le(i,n),E(a,b,i,i))
const ebase=intro('hyp')
const enext=invoke([j,y],[lt(j,n),E(a,b,j,y)],E(a,b,s(j),s(y)),[idx,idx],['hyp',mp(le(idx,n),'hyp',weaken(idx,n))])
const estep=intro(enext)
const proved=induct(idx,ebase,estep)
const leftAt=mp(le(ii,n),spec(j,PE(j),ii),weaken(ii,n,ltLe(ii,jj,n,'hyp',weaken(jj,n))))
const rightAt=mp(le(jj,n),spec(j,PE(j),jj),weaken(jj,n,'hyp'))
const leftEq=sameEntry(a,b,ii,xx,ii,'hyp',leftAt)
const ey=sameEntry(a,b,jj,yy,jj,'hyp',rightAt)
const res=have(all(idx,PE(idx)),proved,change(w=>lt(w,yy),ii,xx,sym(leftEq),change(w=>lt(ii,w),jj,yy,sym(ey),'hyp')))
lemma('finrange_sorted_trace',[a,b,n,ii,jj,xx,yy],[lt(ii,jj),lt(jj,n),E(a,b,0,0),E(a,b,ii,xx),E(a,b,jj,yy),enumStep],lt(xx,yy),res)
const append=entries.get('beta_append')
for(const [id,claim] of [['scope_finrange_count','finrange_count_trace'],['scope_finrange_idx','finrange_idx_trace'],['scope_finrange_sorted','finrange_sorted_trace']]){const row=entries.get(claim);lemma(id,[],[],and(every(append.xs,impl(...append.hs,append.goal)),every(row.xs,impl(...row.hs,row.goal))),both(use('beta_append'),use(claim)))}
const ids=['scope_finrange_count','scope_finrange_idx','scope_finrange_sorted']
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover([]);let failures=0
try{for(const id of ids.filter(k=>process.argv.length<4||process.argv.slice(3).includes(k))){const proof=request(id),task=[...proof.slice(0,2),'?'];const result=await worker.verify(task,proof);if(!result.ok){failures++;console.log(id,JSON.stringify(result.trial.issues.map(({reason,path})=>({reason,path}))));continue}const rec=saveResult(result,join(out,id));console.log(id,rec.arithmetic?.statement??'NEGATIVE ONLY')}}finally{await worker.close()}
assert.equal(failures,0)
