import '../tools/proofs.mjs'
import {vars,v,s,add,mul,eq,lt,le,impl,imp,and,conj,all,every,ex,gens,gen,intro,intros,mp,both,pack,left,right,unpack,obtain,witness,via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr,entries,request} from '../tools/calculus.mjs'
import {refl,zero,weaken,strict,unsucc,conflict,change} from '../tools/order.mjs'
import {entry as E} from '../tools/sequence.mjs'
import {factorial as F,choose as C} from '../tools/graphs.mjs'
import {readFact,sameFact} from '../tools/recursion.mjs'
import {readChoose} from '../tools/pascal.mjs'
import {readEntry,sameEntry} from '../tools/entry.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {mkdirSync} from 'node:fs'
import {join,resolve} from 'node:path'
import assert from 'node:assert/strict'
const [a,b,c,d,e,f,g,h,N,i,j,x,ss,pp,mm,ff,cc,tt,u,y,z,w,fx,cx,s0,p0,m0,t0,ax,fs,cf,si,pi,mi,fi,ci]=vars('inputCode inputStride sumCode sumStride prodCode prodStride multiCode multiStride len i j x sum prod multi fac choose target u y z w fx cx sum0 prod0 multi0 target0 ax fs cf si pi mi fi ci')
const I=(i,x)=>E(a,b,i,x),S=(i,x)=>E(c,d,i,x),P=(i,x)=>E(e,f,i,x),M=(i,x)=>E(g,h,i,x)
const next=(i,x,ss,pp,mm,ff,cc)=>conj(S(s(i),add(ss,x)),P(s(i),mul(ff,pp)),M(s(i),mul(cc,mm)))
const step=every([i,x,ss,pp,mm,ff,cc],impl(lt(i,N),I(i,x),S(i,ss),P(i,pp),M(i,mm),F(x,ff),C(add(ss,x),x,cc),next(i,x,ss,pp,mm,ff,cc)))
const inv=i=>imp(le(i,N),every([ss,pp,mm,tt],impl(S(i,ss),P(i,pp),M(i,mm),F(ss,tt),eq(mul(pp,mm),tt))))
const zsum=sameEntry(c,d,0,ss,0),zprod=sameEntry(e,f,0,pp,1),zm=sameEntry(g,h,0,mm,1)
const zfac=apply('factorial_at_zero',[tt],[change(t=>F(t,tt),ss,0,zsum,'hyp')]);const base=intro(gens([ss,pp,mm,tt],intros(4,via(mul(1,1),rw(pp,1,zprod,rw(mm,1,zm,'ring')),1,'ring',sym(zfac)))))
const selected=invoke([j,ax,si,pi,mi,fi,ci],[lt(j,N),I(j,ax),S(j,si),P(j,pi),M(j,mi),F(ax,fi),C(add(si,ax),ax,ci)],next(j,ax,si,pi,mi,fi,ci),[i,x,s0,p0,m0,fx,cx])
const sumNow=sameEntry(c,d,s(i),ss,add(s0,x),'hyp',left(conj(P(s(i),mul(fx,p0)),M(s(i),mul(cx,m0))),selected))
const prodNow=sameEntry(e,f,s(i),pp,mul(fx,p0),'hyp',left(M(s(i),mul(cx,m0)),right(S(s(i),add(s0,x)),selected)))
const multNow=sameEntry(g,h,s(i),mm,mul(cx,m0),'hyp',right(P(s(i),mul(fx,p0)),right(S(s(i),add(s0,x)),selected)))
const oldBound=mp(le(i,N),'hyp',weaken(i,N))
const prev=invoke([u,y,z,w],[S(i,u),P(i,y),M(i,z),F(u,w)],eq(mul(y,z),w),[s0,p0,m0,t0],['hyp','hyp','hyp','hyp'],oldBound)
const fNow=change(t=>F(t,tt),ss,add(s0,x),sumNow,'hyp')
const chooseEq=apply('nat_add_choose_mul_factorial_mul_factorial',[s0,x,cx,t0,fx,tt],['hyp','hyp','hyp',fNow])
const eqGoal=via(mul(mul(fx,p0),mul(cx,m0)),rw(pp,mul(fx,p0),prodNow,rw(mm,mul(cx,m0),multNow,'ring')),mul(mul(cx,mul(p0,m0)),fx),'ring',mul(mul(cx,t0),fx),rw(mul(p0,m0),t0,prev),chooseEq)
const body=obtain(x,I(i,x),readEntry(a,b,i),obtain(s0,S(i,s0),readEntry(c,d,i),obtain(p0,P(i,p0),readEntry(e,f,i),obtain(m0,M(i,m0),readEntry(g,h,i),readFact(x,fx,readFact(s0,t0,readChoose(add(s0,x),x,cx,eqGoal)))))))
const advance=intro(gens([ss,pp,mm,tt],intros(4,body)))
const [S0,P0,M0,F0]=vars('endSum endProd endMulti endFact')
// End-state product identity for any finite natural coefficient list and its beta traces.
const final=have(all(i,inv(i)),induct(i,base,advance),invoke([ss,pp,mm,tt],[S(N,ss),P(N,pp),M(N,mm),F(ss,tt)],eq(mul(pp,mm),tt),[S0,P0,M0,F0],[],mp(le(N,N),spec(i,inv(i),N),refl(N))))
lemma('scope_multinomial_trace_balance',[a,b,c,d,e,f,g,h,N,S0,P0,M0,F0],[S(0,0),P(0,1),M(0,1),S(N,S0),P(N,P0),M(N,M0),F(S0,F0),step],eq(mul(P0,M0),F0),final)
const keys=['beta_append','factorial_total','scope_multinomial_trace_balance','choose_total','nat_add_choose_mul_factorial_mul_factorial','nat_choose_eq_factorial_div_factorial'];const form=k=>{const r=entries.get(k);return every(r.xs,impl(...r.hs,r.goal))};const pk=ks=>ks.length===1?use(ks[0]):both(use(ks[0]),pk(ks.slice(1)));const id='scope_multinomial';lemma(id,[],[],conj(...keys.map(form)),pk(keys));
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover([]);try{const proof=request(id),res=await worker.verify([...proof.slice(0,2),'?'],proof);if(!res.ok){console.log(JSON.stringify(res.trial.issues?.map(({reason,path})=>({reason,path}))));process.exitCode=1}else{const rec=saveResult(res,join(out,id));console.log(id,rec.arithmetic?.statement??'NEGATIVE ONLY')}}finally{await worker.close()}
