import '../tools/proofs.mjs'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,ex,gen,gens,intro,intros,mp,both,left,right,unpack,obtain,witness,via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr,entries,request} from '../tools/calculus.mjs'
import {refl,zero,weaken,strict,unsucc,conflict,change,posMul,posSucc,ne} from '../tools/order.mjs'
import {entry as E} from '../tools/sequence.mjs'
import {power as P} from '../tools/graphs.mjs'
import {pos} from '../tools/divisibility.mjs'
import {samePower} from '../tools/recursion.mjs'
import {readEntry,sameEntry} from '../tools/entry.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {mkdirSync} from 'node:fs'
import {join,resolve} from 'node:path'
import assert from 'node:assert/strict'
const [m,n,x,y,z,k,a,b,L,i,u,w,t,q]=vars('m n x y z k code stride len i u w t q')
const Z=(n,z)=>and(imp(eq(n,0),eq(z,0)),imp(neg(eq(n,0)),eq(z,1)))
const z0=(n,z,d='hyp',p='hyp')=>mp(eq(n,0),left(imp(neg(eq(n,0)),eq(z,1)),d),p)
const z1=(n,z,d='hyp',p='hyp')=>mp(neg(eq(n,0)),right(imp(eq(n,0),eq(z,0)),d),p)
lemma('scope_zeta_one',[n],[neg(eq(n,0))],Z(n,1),both(intro(absurd(mp(eq(n,0),'hyp','hyp'))),intro('rfl')))
lemma('scope_zeta_zero',[n],[eq(n,0)],Z(n,0),both(intro('rfl'),intro(absurd(mp(eq(n,0),'hyp','hyp')))))
const targ=eq(z,mul(x,y))
const zLeft=via(0,z0(mul(m,n),z,'hyp',rw(m,0,'hyp','ring')),sym(rw(x,0,z0(m,x),'ring')))
const zRight=via(0,z0(mul(m,n),z,'hyp',rw(n,0,'hyp','ring')),sym(rw(y,0,z0(n,y),'ring')))
const pz=posMul(m,n,pos(m),pos(n));const bothNonzero=intro(mp(eq(0,mul(m,n)),ne(0,mul(m,n),pz),sym()))
const zBoth=via(1,z1(mul(m,n),z,'hyp',bothNonzero),sym(rw(x,1,z1(m,x),rw(y,1,z1(n,y),'ring'))))
lemma('scope_zeta_mul',[m,n,x,y,z],[Z(m,x),Z(n,y),Z(mul(m,n),z)],targ,cases(targ,eq(m,0),zLeft,cases(targ,eq(n,0),zRight,zBoth)))
const A=(k,n,z)=>and(imp(eq(k,0),Z(n,z)),imp(neg(eq(k,0)),P(n,k,z)))
const atZ=(k,n,z)=>mp(eq(k,0),left(imp(neg(eq(k,0)),P(n,k,z))))
const atP=(k,n,z)=>mp(neg(eq(k,0)),right(imp(eq(k,0),Z(n,z))))
const aZero=apply('scope_zeta_mul',[m,n,x,y,z],[atZ(k,m,x),atZ(k,n,y),atZ(k,mul(m,n),z)])
const pMul=invoke([u,w],[P(m,k,u),P(n,k,w)],P(mul(m,n),k,mul(u,w)),[x,y],[atP(k,m,x),atP(k,n,y)],spec(t,every([u,w],impl(P(m,t,u),P(n,t,w),P(mul(m,n),t,mul(u,w)))),k,use('power_mul_bases',m,n)))
const aPositive=samePower(mul(m,n),k,z,mul(x,y),atP(k,mul(m,n),z),pMul)
lemma('scope_af_pow_mul',[k,m,n,x,y,z],[A(k,m,x),A(k,n,y),A(k,mul(m,n),z)],targ,cases(targ,eq(k,0),aZero,aPositive))
const step=every([i,x,y],impl(lt(i,L),E(a,b,i,x),Z(s(i),y),E(a,b,s(i),add(x,y))))
const inv=i=>imp(le(i,L),every([x],impl(E(a,b,i,x),eq(x,i))))
const base=intro(gen(x,intro(sameEntry(a,b,0,x,0))))
const hit=invoke([u,w,t],[lt(u,L),E(a,b,u,w),Z(s(u),t)],E(a,b,s(u),add(w,t)),[i,z,1],['hyp','hyp',apply('scope_zeta_one',[s(i)],[intro(mp(eq(0,s(i)),ne(0,s(i),posSucc(i)),sym()))])])
const prev=invoke([u],[E(a,b,i,u)],eq(u,i),[z],['hyp'],mp(le(i,L),'hyp',weaken(i,L)))
const advance=intro(gen(x,intro(obtain(z,E(a,b,i,z),readEntry(a,b,i),via(add(z,1),sameEntry(a,b,s(i),x,add(z,1),'hyp',hit),s(i),rw(z,i,prev,'ring'),'rfl')))))
const end=have(all(i,inv(i)),induct(i,base,advance),invoke([x],[E(a,b,L,x)],eq(x,L),[q],['hyp'],mp(le(L,L),spec(i,inv(i),L),refl(L))))
lemma('scope_zeta_sum',[a,b,L,q],[E(a,b,0,0),E(a,b,L,q),step],eq(q,L),end)
lemma('scope_af_id',[],[],conj(eq(1,1),every([m,n],eq(mul(m,n),mul(m,n)))),both('rfl',gens([m,n],'rfl')))
const keys=['scope_af_id','power_total','power_one_base','scope_zeta_one','scope_zeta_zero','scope_zeta_mul','scope_af_pow_mul','beta_append','scope_zeta_sum'];const form=k=>{const r=entries.get(k);return every(r.xs,impl(...r.hs,r.goal))};const pk=ks=>ks.length===1?use(ks[0]):both(use(ks[0]),pk(ks.slice(1)));const id='scope_arithmetic_pointwise';lemma(id,[],[],conj(...keys.map(form)),pk(keys));
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover([]);try{const proof=request(id),res=await worker.verify([...proof.slice(0,2),'?'],proof);if(!res.ok){console.log(JSON.stringify(res.trial.issues?.map(({reason,path})=>({reason,path}))));process.exitCode=1}else{const rec=saveResult(res,join(out,id));console.log(id,rec.arithmetic?.statement??'NEGATIVE ONLY')}}finally{await worker.close()}
