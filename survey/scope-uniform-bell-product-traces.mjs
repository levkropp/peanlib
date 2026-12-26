import '../tools/proofs.mjs'
import {entries,vars,v,s,add,mul,eq,lt,le,neg,impl,conj,all,every,intro,intros,mp,both,lemma,apply,use,request,via,rw,sym,invoke,obtain,gen,gens,induct} from '../tools/calculus.mjs'
import {refl,zero,weaken,change} from '../tools/order.mjs'
import {entry as E} from '../tools/sequence.mjs'
import {choose as C,sub as S} from '../tools/graphs.mjs'
import {sameEntry,readEntry} from '../tools/entry.mjs'
import {readChoose} from '../tools/pascal.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {mkdirSync} from 'node:fs'
import {join,resolve} from 'node:path'
const [a,b,m,n,i,p,q,x,y,z,w,jj,pp,qq,xx,yy]=vars('code stride groups size index upper lower state coefficient final prev instIndex instUpper instLower instState instCoeff')
const step=(m,n)=>every([jj,pp,qq,xx,yy],impl(lt(jj,m),S(add(mul(jj,n),n),1,pp),S(n,1,qq),C(pp,qq,yy),E(a,b,jj,xx),E(a,b,s(jj),mul(xx,yy))))
const initial=E(a,b,0,1)
const readSub=(v,k,r,body)=>obtain(r,S(v,k,r),use('sub_total',v,k),body)
const stepAt=(m,n,i,p,q,x,y,hi,hp,hq,hy,hx)=>invoke([jj,pp,qq,xx,yy],[lt(jj,m),S(add(mul(jj,n),n),1,pp),S(n,1,qq),C(pp,qq,yy),E(a,b,jj,xx)],E(a,b,s(jj),mul(xx,yy)),[i,p,q,x,y],[hi,hp,hq,hy,hx])
lemma('scope_uniform_zero',[a,b,x],[initial,E(a,b,0,x)],eq(x,1),sameEntry(a,b,0,x,1,'hyp','hyp'))
lemma('scope_uniform_step',[a,b,m,n,i,p,q,x,y,z],[step(m,n),lt(i,m),S(add(mul(i,n),n),1,p),S(n,1,q),C(p,q,y),E(a,b,i,x),E(a,b,s(i),z)],eq(z,mul(x,y)),sameEntry(a,b,s(i),z,mul(x,y),'hyp',stepAt(m,n,i,p,q,x,y)))
const V=i=>{const x=v('state');return impl(le(i,m),all(x,impl(E(a,b,i,x),eq(x,1))))}
const b0=intro(gen(x,intro(sameEntry(a,b,0,x,1,'hyp','hyp'))))
const ih=invoke([xx],[E(a,b,i,xx)],eq(xx,1),[w],['hyp'],mp(le(i,m),'hyp',weaken(i,m)))
const q0=apply('sub_eq_zero',[n,1,q]);const cy=apply('nat_choose_zero_right',[p,y],[change(t=>C(p,t,y),q,0,q0,'hyp')])
const st=stepAt(m,n,i,p,q,w,y)
const evalValue=rw(w,1,ih,rw(y,1,cy,'ring'))
const baseStep=intro(gen(x,intro(obtain(w,E(a,b,i,w),readEntry(a,b,i),readSub(add(mul(i,n),n),1,p,readSub(n,1,q,readChoose(p,q,y,via(mul(w,y),sameEntry(a,b,s(i),x,mul(w,y),'hyp',st),evalValue))))))))
lemma('scope_uniform_small_size',[a,b,m,n],[le(n,1),initial,step(m,n)],all(i,V(i)),induct(i,b0,baseStep))
const eqPQ=apply('sub_unique',[n,1,p,q],[change(t=>S(t,1,p),add(mul(0,n),n),n,'ring','hyp'),'hyp'])
const ch=apply('nat_choose_self',[q,y],[change(t=>C(t,q,y),p,q,eqPQ,'hyp')])
const firstStep=stepAt(1,n,0,p,q,1,y,refl(1),'hyp','hyp','hyp','hyp')
const firstVal=rw(y,1,ch,'ring')
const first=readSub(add(mul(0,n),n),1,p,readSub(n,1,q,readChoose(p,q,y,via(mul(1,y),sameEntry(a,b,1,x,mul(1,y),'hyp',firstStep),firstVal))))
lemma('scope_uniform_one_left',[a,b,n,x],[initial,step(1,n),E(a,b,1,x)],eq(x,1),first)
const ids=['beta_append','factorial_total','scope_uniform_zero','scope_uniform_step','scope_uniform_small_size','scope_uniform_one_left']
const F=id=>{const r=entries.get(id);return every(r.xs,impl(...r.hs,r.goal))}
function pack(ps){return ps.length===1?ps[0]:both(ps[0],pack(ps.slice(1)))}
const id='scope_uniform_bell_product';lemma(id,[],[],conj(...ids.map(F)),pack(ids.map(x=>use(x))))
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover([])
try{const proof=request(id),task=[...proof.slice(0,2),'?'];const result=await worker.verify(task,proof);if(!result.ok){console.log(JSON.stringify(result.trial.issues.map(({reason,path,goal})=>({reason,path,goal}))));process.exitCode=1}else{const rec=saveResult(result,join(out,id));console.log(id,rec.arithmetic?.statement??'NEGATIVE ONLY')}}finally{await worker.close()}
