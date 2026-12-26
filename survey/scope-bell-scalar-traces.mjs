import '../tools/proofs.mjs'
import {entries,vars,v,s,add,mul,eq,lt,le,impl,conj,every,intro,intros,mp,both,lemma,apply,use,request,via,rw,sym,invoke,obtain} from '../tools/calculus.mjs'
import {refl,zero,fromEq} from '../tools/order.mjs'
import {entry as E} from '../tools/sequence.mjs'
import {choose as C} from '../tools/graphs.mjs'
import {sameEntry} from '../tools/entry.mjs'
import {readChoose} from '../tools/pascal.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {mkdirSync} from 'node:fs'
import {join,resolve} from 'node:path'
const[a,b,N,n,c,d,z,x,y,u,w,q,ii,cc,dd,zz,jj,kk,xx,yy,tt]=vars('bellCode bellStride length row sumCode sumStride final choose cellValue prevChoose nextChoose output instRow instSumCode instSumStride instFinal column remaining chooseVal bellVal prevSum')
const rs=(n,c,d)=>every([jj,kk,xx,yy,tt],impl(le(jj,n),eq(add(jj,kk),n),C(n,jj,xx),E(a,b,kk,yy),E(c,d,jj,tt),E(c,d,s(jj),add(tt,mul(xx,yy)))))
const BStep=every([ii,cc,dd,zz],impl(lt(ii,N),E(cc,dd,0,0),rs(ii,cc,dd),E(cc,dd,s(ii),zz),E(a,b,s(ii),zz)))
lemma('scope_bell_origin',[a,b,x],[E(a,b,0,1),E(a,b,0,x)],eq(x,1),sameEntry(a,b,0,x,1,'hyp','hyp'))
const bellStep=invoke([ii,cc,dd,zz],[lt(ii,N),E(cc,dd,0,0),rs(ii,cc,dd),E(cc,dd,s(ii),zz)],E(a,b,s(ii),zz),[n,c,d,z])
lemma('scope_bell_step',[a,b,N,n,c,d,z,q],[BStep,lt(n,N),E(c,d,0,0),rs(n,c,d),E(c,d,s(n),z),E(a,b,s(n),q)],eq(q,z),sameEntry(a,b,s(n),q,z,'hyp',bellStep))
const rowAt=(n,j,k,x,y,t,lj,he,hx,hy,ht)=>invoke([jj,kk,xx,yy,tt],[le(jj,n),eq(add(jj,kk),n),C(n,jj,xx),E(a,b,kk,yy),E(c,d,jj,tt)],E(c,d,s(jj),add(tt,mul(xx,yy))),[j,k,x,y,t],[lj,he,hx,hy,ht])
const ch00=apply('nat_choose_zero_right',[0,x]),step0=rowAt(0,0,0,x,1,0,refl(0),'ring','hyp','hyp','hyp'),v0=rw(x,1,ch00,'ring')
lemma('scope_bell_one_row',[a,b,c,d,z],[E(a,b,0,1),E(c,d,0,0),rs(0,c,d),E(c,d,1,z)],eq(z,1),readChoose(0,0,x,via(add(0,mul(x,1)),sameEntry(c,d,1,z,add(0,mul(x,1)),'hyp',step0),v0)))
const ch10=apply('nat_choose_zero_right',[1,x]),ch11=apply('nat_choose_self',[1,y]),step10=rowAt(1,0,1,x,1,0,zero(1),'ring','hyp','hyp','hyp'),step11=rowAt(1,1,0,y,1,add(0,mul(x,1)),refl(1),'ring','hyp','hyp',step10),v1=rw(x,1,ch10,rw(y,1,ch11,'ring'))
lemma('scope_bell_two_row',[a,b,c,d,z],[E(a,b,0,1),E(a,b,1,1),E(c,d,0,0),rs(1,c,d),E(c,d,2,z)],eq(z,2),readChoose(1,0,x,readChoose(1,1,y,via(add(add(0,mul(x,1)),mul(y,1)),sameEntry(c,d,2,z,add(add(0,mul(x,1)),mul(y,1)),'hyp',step11),v1))))
const ids=['beta_append','factorial_total','scope_bell_origin','scope_bell_step','scope_bell_one_row','scope_bell_two_row']
const F=id=>{const r=entries.get(id);return every(r.xs,impl(...r.hs,r.goal))}
function pack(ps){return ps.length===1?ps[0]:both(ps[0],pack(ps.slice(1)))}
const id='scope_bell_scalar';lemma(id,[],[],conj(...ids.map(F)),pack(ids.map(x=>use(x))))
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover([])
try{const proof=request(id),task=[...proof.slice(0,2),'?'];const result=await worker.verify(task,proof);if(!result.ok){console.log(JSON.stringify(result.trial.issues.map(({reason,path,goal})=>({reason,path,goal}))));process.exitCode=1}else{const rec=saveResult(result,join(out,id));console.log(id,rec.arithmetic?.statement??'NEGATIVE ONLY')}}finally{await worker.close()}
