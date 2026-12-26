import '../tools/proofs.mjs'
import {entries,vars,v,s,add,mul,eq,lt,le,impl,conj,every,intro,intros,mp,both,lemma,apply,use,request,via,rw,sym,invoke,obtain} from '../tools/calculus.mjs'
import {refl,zero} from '../tools/order.mjs'
import {entry as E} from '../tools/sequence.mjs'
import {sameEntry} from '../tools/entry.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {mkdirSync} from 'node:fs'
import {join,resolve} from 'node:path'
const[a,b,N,n,c,d,z,x,y,u,w,q,ii,cc,dd,zz,jj,kk,xx,yy,tt]=vars('catCode catStride length row sumCode sumStride final first cellValue prev next output instRow instSumCode instSumStride instFinal column remaining leftVal rightVal prevSum')
const rs=(n,c,d)=>every([jj,kk,xx,yy,tt],impl(le(jj,n),eq(add(jj,kk),n),E(a,b,jj,xx),E(a,b,kk,yy),E(c,d,jj,tt),E(c,d,s(jj),add(tt,mul(xx,yy)))))
const CatStep=every([ii,cc,dd,zz],impl(lt(ii,N),E(cc,dd,0,0),rs(ii,cc,dd),E(cc,dd,s(ii),zz),E(a,b,s(ii),zz)))
lemma('scope_catalan_origin',[a,b,x],[E(a,b,0,1),E(a,b,0,x)],eq(x,1),sameEntry(a,b,0,x,1,'hyp','hyp'))
const catStep=invoke([ii,cc,dd,zz],[lt(ii,N),E(cc,dd,0,0),rs(ii,cc,dd),E(cc,dd,s(ii),zz)],E(a,b,s(ii),zz),[n,c,d,z])
lemma('scope_catalan_step',[a,b,N,n,c,d,z,q],[CatStep,lt(n,N),E(c,d,0,0),rs(n,c,d),E(c,d,s(n),z),E(a,b,s(n),q)],eq(q,z),sameEntry(a,b,s(n),q,z,'hyp',catStep))
const rowAt=(n,j,k,x,y,t,lj,he,hx,hy,ht)=>invoke([jj,kk,xx,yy,tt],[le(jj,n),eq(add(jj,kk),n),E(a,b,jj,xx),E(a,b,kk,yy),E(c,d,jj,tt)],E(c,d,s(jj),add(tt,mul(xx,yy))),[j,k,x,y,t],[lj,he,hx,hy,ht])
const step0=rowAt(0,0,0,1,1,0,refl(0),'ring','hyp','hyp','hyp')
lemma('scope_catalan_one_row',[a,b,c,d,z],[E(a,b,0,1),E(c,d,0,0),rs(0,c,d),E(c,d,1,z)],eq(z,1),via(add(0,mul(1,1)),sameEntry(c,d,1,z,add(0,mul(1,1)),'hyp',step0),'ring'))
const s10=rowAt(1,0,1,1,1,0,zero(1),'ring','hyp','hyp','hyp'),s11=rowAt(1,1,0,1,1,add(0,mul(1,1)),refl(1),'ring','hyp','hyp',s10)
lemma('scope_catalan_two_row',[a,b,c,d,z],[E(a,b,0,1),E(a,b,1,1),E(c,d,0,0),rs(1,c,d),E(c,d,2,z)],eq(z,2),via(add(add(0,mul(1,1)),mul(1,1)),sameEntry(c,d,2,z,add(add(0,mul(1,1)),mul(1,1)),'hyp',s11),'ring'))
const t20=add(0,mul(1,2)),t21=add(t20,mul(1,1)),t22=add(t21,mul(2,1))
const s20=rowAt(2,0,2,1,2,0,zero(2),'ring','hyp','hyp','hyp'),s21=rowAt(2,1,1,1,1,t20,use('le_succ',1),'ring','hyp','hyp',s20),s22=rowAt(2,2,0,2,1,t21,refl(2),'ring','hyp','hyp',s21)
lemma('scope_catalan_three_row',[a,b,c,d,z],[E(a,b,0,1),E(a,b,1,1),E(a,b,2,2),E(c,d,0,0),rs(2,c,d),E(c,d,3,z)],eq(z,5),via(t22,sameEntry(c,d,3,z,t22,'hyp',s22),'ring'))
const ids=['beta_append','scope_catalan_origin','scope_catalan_step','scope_catalan_one_row','scope_catalan_two_row','scope_catalan_three_row']
const F=id=>{const r=entries.get(id);return every(r.xs,impl(...r.hs,r.goal))}
function pack(ps){return ps.length===1?ps[0]:both(ps[0],pack(ps.slice(1)))}
const id='scope_catalan_scalar';lemma(id,[],[],conj(...ids.map(F)),pack(ids.map(x=>use(x))))
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover([])
try{const proof=request(id),task=[...proof.slice(0,2),'?'];const result=await worker.verify(task,proof);if(!result.ok){console.log(JSON.stringify(result.trial.issues.map(({reason,path,goal})=>({reason,path,goal}))));process.exitCode=1}else{const rec=saveResult(result,join(out,id));console.log(id,rec.arithmetic?.statement??'NEGATIVE ONLY')}}finally{await worker.close()}
