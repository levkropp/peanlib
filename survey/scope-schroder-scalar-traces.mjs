import '../tools/proofs.mjs'
import {entries,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,conj,all,every,exists,intro,intros,mp,both,lemma,apply,use,request,via,rw,sym,invoke,obtain,obtainAll,unpack,gen,gens,induct,cases,witness,spec,absurd} from '../tools/calculus.mjs'
import {refl,zero,weaken,change,strict,unsucc,conflict,trans} from '../tools/order.mjs'
import {entry as E,divides as dvd} from '../tools/sequence.mjs'
import {sameEntry,readEntry} from '../tools/entry.mjs'
import {pos} from '../tools/divisibility.mjs'
import {mulDivides,dividesMul} from '../tools/scaling.mjs'
import {quotient as Q} from '../tools/graphs.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {mkdirSync} from 'node:fs'
import {join,resolve} from 'node:path'
const[a,b,N,n,c,d,z,x,y,u,w,q,ii,cc,dd,zz,jj,kk,xx,yy,tt]=vars('catCode catStride length row sumCode sumStride final first cellValue prev next output instRow instSumCode instSumStride instFinal column remaining leftVal rightVal prevSum')
const rs=(n,c,d)=>every([jj,kk,xx,yy,tt],impl(le(jj,n),eq(add(jj,kk),n),E(a,b,jj,xx),E(a,b,kk,yy),E(c,d,jj,tt),E(c,d,s(jj),add(tt,mul(xx,yy)))))
const SchStep=every([ii,cc,dd,zz,u],impl(lt(ii,N),E(a,b,ii,u),E(cc,dd,0,0),rs(ii,cc,dd),E(cc,dd,s(ii),zz),E(a,b,s(ii),add(u,zz))))
lemma('scope_schroder_origin',[a,b,x],[E(a,b,0,1),E(a,b,0,x)],eq(x,1),sameEntry(a,b,0,x,1,'hyp','hyp'))
const schStep=invoke([ii,cc,dd,zz,u],[lt(ii,N),E(a,b,ii,u),E(cc,dd,0,0),rs(ii,cc,dd),E(cc,dd,s(ii),zz)],E(a,b,s(ii),add(u,zz)),[n,c,d,z,x])
lemma('scope_schroder_step',[a,b,N,n,c,d,z,x,q],[SchStep,lt(n,N),E(a,b,n,x),E(c,d,0,0),rs(n,c,d),E(c,d,s(n),z),E(a,b,s(n),q)],eq(q,add(x,z)),sameEntry(a,b,s(n),q,add(x,z),'hyp',schStep))
const rowAt=(n,j,k,x,y,t,lj,he,hx,hy,ht)=>invoke([jj,kk,xx,yy,tt],[le(jj,n),eq(add(jj,kk),n),E(a,b,jj,xx),E(a,b,kk,yy),E(c,d,jj,tt)],E(c,d,s(jj),add(tt,mul(xx,yy))),[j,k,x,y,t],[lj,he,hx,hy,ht])
const step0=rowAt(0,0,0,1,1,0,refl(0),'ring','hyp','hyp','hyp')
lemma('scope_schroder_one_row',[a,b,c,d,z],[E(a,b,0,1),E(c,d,0,0),rs(0,c,d),E(c,d,1,z)],eq(z,1),via(add(0,mul(1,1)),sameEntry(c,d,1,z,add(0,mul(1,1)),'hyp',step0),'ring'))
const s10=rowAt(1,0,1,1,2,0,zero(1),'ring','hyp','hyp','hyp'),s11=rowAt(1,1,0,2,1,add(0,mul(1,2)),refl(1),'ring','hyp','hyp',s10)
lemma('scope_schroder_two_row',[a,b,c,d,z],[E(a,b,0,1),E(a,b,1,2),E(c,d,0,0),rs(1,c,d),E(c,d,2,z)],eq(z,4),via(add(add(0,mul(1,2)),mul(2,1)),sameEntry(c,d,2,z,add(add(0,mul(1,2)),mul(2,1)),'hyp',s11),'ring'))
const [i,j,k,t,vv,rr,rv]=vars('prefix row evenComplement firstValue secondValue instIndex instValue')
const parRow=every([rr,rv],impl(le(rr,n),lt(0,rr),E(a,b,rr,rv),dvd(2,rv)))
const ParInv=i=>{const x=v('entry');return impl(le(i,s(n)),all(x,imp(E(c,d,i,x),dvd(2,x))))}
const zeroDvd=witness(0,'ring')
const baseParity=intro(gen(x,intro(change(z=>dvd(2,z),0,x,sym(sameEntry(c,d,0,x,0,'hyp','hyp')),zeroDvd))))
const iLe=unsucc(i,n,'hyp')
const kLe=change(z=>le(k,z),add(i,k),n,'hyp',change(z=>le(k,z),add(k,i),add(i,k),'ring',witness(i)))
const tParity=invoke([rv],[E(c,d,i,rv)],dvd(2,rv),[w],['hyp'],mp(le(i,s(n)),'hyp',weaken(i,s(n))))
const px=invoke([rr,rv],[le(rr,n),lt(0,rr),E(a,b,rr,rv)],dvd(2,rv),[i,t],[iLe,pos(i),'hyp'])
const kPos=change(z=>lt(0,z),n,k,via(add(i,k),sym(),rw(i,0,'hyp','ring')),'hyp')
const py=invoke([rr,rv],[le(rr,n),lt(0,rr),E(a,b,rr,rv)],dvd(2,rv),[k,vv],[kLe,kPos,'hyp'])
const prodEven=cases(dvd(2,mul(t,vv)),eq(i,0),dividesMul(2,t,vv,py),mulDivides(2,t,vv,px))
const sumEven=apply('dvd_add',[2,w,mul(t,vv)],[tParity,prodEven])
const st=rowAt(n,i,k,t,vv,w,iLe,'hyp','hyp','hyp','hyp')
const rowAns=change(z=>dvd(2,z),add(w,mul(t,vv)),x,sym(sameEntry(c,d,s(i),x,add(w,mul(t,vv)),'hyp',st)),sumEven)
const parStep=intro(gen(x,intro(obtain(k,eq(add(i,k),n),iLe,obtain(t,E(a,b,i,t),readEntry(a,b,i),obtain(vv,E(a,b,k,vv),readEntry(a,b,k),obtain(w,E(c,d,i,w),readEntry(c,d,i),rowAns)))))))
lemma('scope_schroder_row_even',[a,b,n,c,d],[lt(0,n),parRow,E(c,d,0,0),rs(n,c,d)],all(i,ParInv(i)),induct(i,baseParity,parStep))
const rows=n=>{const [c,d,z]=vars('rowCode rowStride rowEnd');return exists([c,d,z],conj(E(c,d,0,0),rs(n,c,d),E(c,d,s(n),z)))}
const rowsTotal=all(ii,impl(lt(ii,N),rows(ii)))
const Strong=i=>{const [j,x]=vars('strongIndex state');return every([j,x],impl(le(j,i),le(j,N),lt(0,j),E(a,b,j,x),dvd(2,x)))}
const baseStrong=gens([j,x],intros(4,absurd(conflict(0,j,'hyp','hyp'))))
const old=invoke([rr,rv],[le(rr,i),le(rr,N),lt(0,rr),E(a,b,rr,rv)],dvd(2,rv),[j,x],[unsucc(j,i,strict(j,s(i),'hyp','hyp')),'hyp','hyp','hyp'])
const inN=change(z=>le(z,N),j,s(i),'hyp','hyp')
const rowExists=invoke([ii],[lt(ii,N)],rows(ii),[i],[inN])
const schAt=invoke([ii,cc,dd,zz,u],[lt(ii,N),E(a,b,ii,u),E(cc,dd,0,0),rs(ii,cc,dd),E(cc,dd,s(ii),zz)],E(a,b,s(ii),add(u,zz)),[i,c,d,z,t],[inN,'hyp','hyp','hyp','hyp'])
const eqCurrent=sameEntry(a,b,s(i),x,add(t,z),change(q=>E(a,b,q,x),j,s(i),'hyp','hyp'),schAt)
const oldPar=invoke([rr,rv],[le(rr,i),le(rr,N),lt(0,rr),E(a,b,rr,rv)],dvd(2,rv),[i,t],[refl(i),weaken(i,N,inN),pos(i),'hyp'])
const rowIH=gens([rr,rv],intros(3,invoke([jj,xx],[le(jj,i),le(jj,N),lt(0,jj),E(a,b,jj,xx)],dvd(2,xx),[rr,rv],['hyp',trans(rr,i,N,'hyp',weaken(i,N,inN)),'hyp','hyp'])))
// ParInv uses n in the original closure; specialize the returned invariant explicitly at row length i.
const parAt=(j,n)=>{const x=v('state');return impl(le(j,s(n)),all(x,imp(E(c,d,j,x),dvd(2,x))))}
const rowParFixed=invoke([rv],[E(c,d,s(i),rv)],dvd(2,rv),[z],['hyp'],mp(le(s(i),s(i)),spec(rr,parAt(rr,i),s(i),apply('scope_schroder_row_even',[a,b,i,c,d],[pos(i),rowIH,'hyp','hyp'])),refl(s(i))))
const regular=apply('dvd_add',[2,t,z],[oldPar,rowParFixed])
const tOne=sameEntry(a,b,0,t,1,change(q=>E(a,b,q,t),i,0,'hyp','hyp'),'hyp')
const zOne=apply('scope_schroder_one_row',[a,b,c,d,z],['hyp','hyp',change(q=>rs(q,c,d),i,0,'hyp','hyp'),change(q=>E(c,d,s(q),z),i,0,'hyp','hyp')])
const atZero=witness(1,rw(t,1,tOne,rw(z,1,zOne,'ring')))
const ansEven=change(q=>dvd(2,q),add(t,z),x,sym(eqCurrent),cases(dvd(2,add(t,z)),eq(i,0),atZero,regular))
const readPrev=obtain(t,E(a,b,i,t),readEntry(a,b,i),ansEven)
const newEven=obtainAll([c,d,z],conj(E(c,d,0,0),rs(i,c,d),E(c,d,s(i),z)),rowExists,unpack([E(c,d,0,0),rs(i,c,d),E(c,d,s(i),z)],'hyp',readPrev))
const stepStrong=gens([j,x],intros(4,cases(dvd(2,x),eq(j,s(i)),newEven,old)))
lemma('scope_schroder_even',[a,b,N],[E(a,b,0,1),SchStep,rowsTotal],all(i,Strong(i)),induct(i,baseStrong,stepStrong))
lemma('scope_schroder_small_const',[],[],eq(1,1),'rfl')
const ids=['beta_append','scope_schroder_origin','scope_schroder_step','scope_schroder_one_row','scope_schroder_two_row','scope_schroder_even','scope_schroder_small_const','quotient_unique','mul_quotient_of_dvd']
const F=id=>{const r=entries.get(id);return every(r.xs,impl(...r.hs,r.goal))}
function pack(ps){return ps.length===1?ps[0]:both(ps[0],pack(ps.slice(1)))}
const id='scope_schroder_scalar';lemma(id,[],[],conj(...ids.map(F)),pack(ids.map(x=>use(x))))
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover([])
try{const proof=request(id),task=[...proof.slice(0,2),'?'];const result=await worker.verify(task,proof);if(!result.ok){console.log(JSON.stringify(result.trial.issues.map(({reason,path,goal})=>({reason,path,goal}))));process.exitCode=1}else{const rec=saveResult(result,join(out,id));console.log(id,rec.arithmetic?.statement??'NEGATIVE ONLY')}}finally{await worker.close()}
