import '../tools/proofs.mjs'
import {entries,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,conj,all,every,intro,intros,mp,both,lemma,apply,use,request,witness,via,rw,sym,absurd,gen,gens,have,invoke,induct,obtain,spec} from '../tools/calculus.mjs'
import {refl,zero,ltLe,leLt,conflict,convert,times,strict,timesLt,notLe,change,weaken,plus,succLe,trans,unsucc,prev,ne} from '../tools/order.mjs'
import {entry as E} from '../tools/sequence.mjs'
import {readEntry,sameEntry} from '../tools/entry.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {mkdirSync} from 'node:fs'
import {join,resolve} from 'node:path'
const [a,b,N,K,A,B,i,j,k,x,y,z,h,t,u,vv,w,ii,jj,kk,xx,yy]=vars('code stride rows cols alpha beta row col pred curr previous answer h t u v w instRow instCol instPred instCurrent instPrevious')
const ix=(i,j)=>add(mul(i,s(K)),j),cell=(i,j,x)=>E(a,b,ix(i,j),x),read=(i,j)=>readEntry(a,b,ix(i,j)),same=(i,j,x,y,p,q)=>sameEntry(a,b,ix(i,j),x,y,p,q)
const weight=(i,j)=>add(mul(A,i),mul(B,j)),val=(i,j,x,y)=>add(mul(weight(i,j),x),y)
const origin=cell(0,0,1),row0=every([jj],impl(lt(0,jj),le(jj,K),cell(0,jj,0))),col0=all(ii,impl(lt(ii,N),cell(s(ii),0,0)))
const step=every([ii,jj,kk,xx,yy],impl(lt(ii,N),le(jj,K),eq(jj,s(kk)),cell(ii,jj,xx),cell(ii,kk,yy),cell(s(ii),jj,val(ii,jj,xx,yy))))
const hs=[origin,row0,col0,step]
const off=(i)=>{const [j,x]=vars("offCol offValue");return impl(le(i,N),every([j,x],impl(le(j,K),lt(i,j),cell(i,j,x),eq(x,0))))}
const base=intro(gens([j,x],intros(3,same(0,j,x,0,'hyp',invoke([jj],[lt(0,jj),le(jj,K)],cell(0,jj,0),[j])))))
const jPos=leLt(0,s(i),j,zero(s(i)),'hyp')
const iLe=weaken(i,N,'hyp')
const predLe=change(q=>le(q,K),j,s(k),'hyp','hyp')
const kLe=weaken(k,K,predLe)
const oldJ=leLt(i,s(i),j,use('le_succ',i),'hyp')
const oldK=unsucc(s(i),k,change(q=>lt(s(i),q),j,s(k),'hyp','hyp'))
const iLt= 'hyp'
const rJ=invoke([jj,xx],[le(jj,K),lt(i,jj),cell(i,jj,xx)],eq(xx,0),[j,y],['hyp',oldJ,'hyp'],mp(le(i,N),'hyp',iLe))
const rK=invoke([jj,xx],[le(jj,K),lt(i,jj),cell(i,jj,xx)],eq(xx,0),[k,z],[kLe,oldK,'hyp'],mp(le(i,N),'hyp',iLe))
const next=invoke([ii,jj,kk,xx,yy],[lt(ii,N),le(jj,K),eq(jj,s(kk)),cell(ii,jj,xx),cell(ii,kk,yy)],cell(s(ii),jj,val(ii,jj,xx,yy)),[i,j,k,y,z],[iLt,'hyp','hyp','hyp','hyp'])
const valueEq=rw(y,0,rJ,rw(z,0,rK,'ring'))
const nzj=intro(mp(eq(0,j),ne(0,j,jPos),sym()))
const answerOff=via(val(i,j,y,z),same(s(i),j,x,val(i,j,y,z),'hyp',next),valueEq)
const readBothOff=obtain(y,cell(i,j,y),read(i,j),obtain(z,cell(i,k,z),read(i,k),answerOff))
const stepOff=intro(gens([j,x],intros(3,obtain(k,eq(j,s(k)),prev(j,nzj),readBothOff))))
lemma('scope_stirling_off',[a,b,N,K,A,B],hs,all(i,off(i)),induct(i,base,stepOff))
const diag=(i)=>{const x=v("diagValue");return impl(le(i,N),le(i,K),all(x,imp(cell(i,i,x),eq(x,1))))}
const baseD=intros(2,gen(x,intro(same(0,0,x,1,'hyp',origin==='hyp'?'hyp':'hyp'))))
const prevN=weaken(i,N),prevK=weaken(i,K)
const dOff=invoke([jj,xx],[le(jj,K),lt(i,jj),cell(i,jj,xx)],eq(xx,0),[s(i),y],['hyp',use('le_refl',s(i)),'hyp'],mp(le(i,N),spec(t,off(t),i,apply('scope_stirling_off',[a,b,N,K,A,B])),prevN))
const dPrev=invoke([xx],[cell(i,i,xx)],eq(xx,1),[z],['hyp'],mp(le(i,K),mp(le(i,N),'hyp',prevN),prevK))
const dNext=invoke([ii,jj,kk,xx,yy],[lt(ii,N),le(jj,K),eq(jj,s(kk)),cell(ii,jj,xx),cell(ii,kk,yy)],cell(s(ii),jj,val(ii,jj,xx,yy)),[i,s(i),i,y,z],['hyp','hyp','rfl','hyp','hyp'])
const dEq=rw(y,0,dOff,rw(z,1,dPrev,'ring'))
const answerD=via(val(i,s(i),y,z),same(s(i),s(i),x,val(i,s(i),y,z),'hyp',dNext),dEq)
const readBothD=obtain(y,cell(i,s(i),y),read(i,s(i)),obtain(z,cell(i,i,z),read(i,i),answerD))
const stepD=intros(2,gen(x,intro(readBothD)))
lemma('scope_stirling_diag',[a,b,N,K,A,B],hs,all(i,diag(i)),induct(i,baseD,stepD))
lemma('scope_stirling_origin_out',[a,b,K,x],[origin,cell(0,0,x)],eq(x,1),same(0,0,x,1,'hyp','hyp'))
lemma('scope_stirling_row_out',[a,b,K,j,x],[row0,lt(0,j),le(j,K),cell(0,j,x)],eq(x,0),same(0,j,x,0,'hyp',invoke([jj],[lt(0,jj),le(jj,K)],cell(0,jj,0),[j])))
lemma('scope_stirling_col_out',[a,b,N,K,i,x],[col0,lt(i,N),cell(s(i),0,x)],eq(x,0),same(s(i),0,x,0,'hyp',invoke([ii],[lt(ii,N)],cell(s(ii),0,0),[i])))
lemma('scope_stirling_step_out',[a,b,N,K,A,B,i,j,k,x,y,z],[step,lt(i,N),le(j,K),eq(j,s(k)),cell(i,j,x),cell(i,k,y),cell(s(i),j,z)],eq(z,val(i,j,x,y)),same(s(i),j,z,val(i,j,x,y),'hyp',invoke([ii,jj,kk,xx,yy],[lt(ii,N),le(jj,K),eq(jj,s(kk)),cell(ii,jj,xx),cell(ii,kk,yy)],cell(s(ii),jj,val(ii,jj,xx,yy)),[i,j,k,x,y])))
const ids=['beta_append','scope_stirling_off','scope_stirling_diag','scope_stirling_origin_out','scope_stirling_row_out','scope_stirling_col_out','scope_stirling_step_out']
const F=id=>{const r=entries.get(id);return every(r.xs,impl(...r.hs,r.goal))}
function pack(ps){return ps.length===1?ps[0]:both(ps[0],pack(ps.slice(1)))}
const id='scope_stirling_triangle';lemma(id,[],[],conj(...ids.map(F)),pack(ids.map(x=>use(x))))
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover([])
try{const proof=request(id),task=[...proof.slice(0,2),'?'];const result=await worker.verify(task,proof);if(!result.ok){console.log(JSON.stringify(result.trial.issues));process.exitCode=1}else{const rec=saveResult(result,join(out,id));console.log(id,rec.arithmetic?.statement??'NEGATIVE ONLY')}}finally{await worker.close()}
