import '../tools/proofs.mjs'
import {entries,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,conj,all,every,intro,intros,mp,both,lemma,apply,use,request,witness,via,rw,sym,absurd,gen,gens,have,invoke,induct,obtain,spec} from '../tools/calculus.mjs'
import {refl,zero,ltLe,leLt,conflict,convert,times,strict,timesLt,notLe,change,weaken,plus,succLe,trans,unsucc,prev,ne} from '../tools/order.mjs'
import {factorial as F,choose as C} from '../tools/graphs.mjs'
import {readFact} from '../tools/recursion.mjs'
import {readChoose,stepChoose} from '../tools/pascal.mjs'
import {nextFact,zeroFact} from '../tools/fact.mjs'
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

const diagAt=(i,x,hn,hk,hcell)=>invoke([xx],[cell(i,i,xx)],eq(xx,1),[x],[hcell],mp(le(i,K),mp(le(i,N),spec(t,diag(t),i,apply('scope_stirling_diag',[a,b,N,K,A,B])),hn),hk))
const stepAt=(i,j,k,x,y,hi,hj,he,hx,hy)=>invoke([ii,jj,kk,xx,yy],[lt(ii,N),le(jj,K),eq(jj,s(kk)),cell(ii,jj,xx),cell(ii,kk,yy)],cell(s(ii),jj,val(ii,jj,xx,yy)),[i,j,k,x,y],[hi,hj,he,hx,hy])
const colAt=(i,h)=>invoke([ii],[lt(ii,N)],cell(s(ii),0,0),[i],[h])
const first=(i)=>{const [f,q]=vars('factVal stirVal');return impl(le(s(i),N),le(1,K),every([f,q],impl(F(i,f),cell(s(i),1,q),eq(q,f))))}
const fBase=intros(2,gens([u,x],intros(2,via(1,diagAt(1,x,'hyp','hyp','hyp'),sym(zeroFact(u,'hyp'))))))
const fOld=invoke([xx,yy],[F(i,xx),cell(s(i),1,yy)],eq(yy,xx),[u,y],['hyp','hyp'],mp(le(1,K),mp(le(s(i),N),'hyp',weaken(s(i),N)), 'hyp'))
const fFact=nextFact(i,u,z,'hyp','hyp')
const fStep=stepAt(s(i),1,0,y,0,'hyp','hyp','rfl','hyp',colAt(i,weaken(s(i),N)))
const fEval=rw(A,1,'hyp',rw(B,0,'hyp',rw(y,u,fOld,'ring')))
const fAns=via(val(s(i),1,y,0),same(s(s(i)),1,x,val(s(i),1,y,0),'hyp',fStep),mul(s(i),u),fEval,sym(fFact))
const fInd=intros(2,gens([z,x],intros(2,readFact(i,u,obtain(y,cell(s(i),1,y),read(s(i),1),fAns)))))
lemma('scope_stirling_first_right',[a,b,N,K,A,B],[...hs,eq(A,1),eq(B,0)],all(i,first(i)),induct(i,fBase,fInd))
const second=(i)=>{const x=v('stirVal');return impl(le(s(i),N),le(1,K),all(x,imp(cell(s(i),1,x),eq(x,1))))}
const secBase=intros(2,gen(x,intro(diagAt(1,x,'hyp','hyp','hyp'))))
const secOld=invoke([xx],[cell(s(i),1,xx)],eq(xx,1),[y],['hyp'],mp(le(1,K),mp(le(s(i),N),'hyp',weaken(s(i),N)),'hyp'))
const secStep=stepAt(s(i),1,0,y,0,'hyp','hyp','rfl','hyp',colAt(i,weaken(s(i),N)))
const secEval=rw(A,0,'hyp',rw(B,1,'hyp',rw(y,1,secOld,'ring')))
const secAns=via(val(s(i),1,y,0),same(s(s(i)),1,x,val(s(i),1,y,0),'hyp',secStep),secEval)
const secInd=intros(2,gen(x,intro(obtain(y,cell(s(i),1,y),read(s(i),1),secAns))))
lemma('scope_stirling_second_right',[a,b,N,K,A,B],[...hs,eq(A,0),eq(B,1)],all(i,second(i)),induct(i,secBase,secInd))
const near=(i)=>{const [f,q]=vars('chooseVal stirVal');return impl(le(s(i),N),le(i,K),every([f,q],impl(C(s(i),2,f),cell(s(i),i,q),eq(q,f))))}
const nearBase=intros(2,gens([z,x],intros(2,via(0,same(1,0,x,0,'hyp',colAt(0,'hyp')),sym(apply('nat_choose_succ_self',[1,z]))))))
const nearOld=invoke([xx,yy],[C(s(i),2,xx),cell(s(i),i,yy)],eq(yy,xx),[u,y],['hyp','hyp'],mp(le(i,K),mp(le(s(i),N),'hyp',weaken(s(i),N)),weaken(i,K)))
const nearDiag=diagAt(s(i),vv,weaken(s(i),N),'hyp','hyp')
const nearStep=stepAt(s(i),s(i),i,vv,y,'hyp','hyp','rfl','hyp','hyp')
const chOne=apply('nat_choose_one_right',[s(i),w])
const chStep=stepChoose(s(i),1,z,w,u,'hyp','hyp','hyp')
const nearWeight=via(mul(add(A,B),s(i)),'ring',rw(add(A,B),1,'hyp','ring'))
const nearVal=rw(vv,1,nearDiag,rw(y,u,nearOld,rw(weight(s(i),s(i)),s(i),nearWeight,'ring')))
const nearAns=via(val(s(i),s(i),vv,y),same(s(s(i)),s(i),x,val(s(i),s(i),vv,y),'hyp',nearStep),add(s(i),u),nearVal,add(w,u),rw(w,s(i),chOne),sym(chStep))
const nearInd=intros(2,gens([z,x],intros(2,readChoose(s(i),2,u,readChoose(s(i),1,w,obtain(y,cell(s(i),i,y),read(s(i),i),obtain(vv,cell(s(i),s(i),vv),read(s(i),s(i)),nearAns)))))))
lemma('scope_stirling_near',[a,b,N,K,A,B],[...hs,eq(add(A,B),1)],all(i,near(i)),induct(i,nearBase,nearInd))
const ids=['beta_append','scope_stirling_first_right','scope_stirling_second_right','scope_stirling_near','factorial_total']
const Formula=id=>{const r=entries.get(id);return every(r.xs,impl(...r.hs,r.goal))}
function pack(ps){return ps.length===1?ps[0]:both(ps[0],pack(ps.slice(1)))}
const id='scope_stirling_boundary';lemma(id,[],[],conj(...ids.map(Formula)),pack(ids.map(x=>use(x))))
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover([])
try{const proof=request(id),task=[...proof.slice(0,2),'?'];console.log("dep36",proof[2][1][36][0]);const result=await worker.verify(task,proof);if(!result.ok){console.log(JSON.stringify(result.trial.issues.map(({reason,path,goal,claim})=>({reason,path,goal,claim,parent:path.slice(0,-1).reduce((x,i)=>x?.[i],proof)}))));process.exitCode=1}else{const rec=saveResult(result,join(out,id));console.log(id,rec.arithmetic?.statement??'NEGATIVE ONLY')}}finally{await worker.close()}
