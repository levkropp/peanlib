import '../tools/proofs.mjs'
import {entries,request,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,gen,gens,intro,intros,mp,pack,both,left,right,unpack,via,sym,rw,lemma,apply,use,have,spec,invoke,absurd,cases,witness,ex,obtain} from '../tools/calculus.mjs'
import {ne,refl,zero,fromEq,trans,plus,times,convert,change,conflict,ltLe,notLe,notLt,posSucc} from '../tools/order.mjs'
import {power as P} from '../tools/graphs.mjs'
import {divides as dvd,prime as Pr} from '../tools/sequence.mjs'
import {bound} from '../tools/prime.mjs'
import {dvdLE} from '../tools/divisibility.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
const [p,d,e,x,k,z]=vars('p d e x k z')
const pn=intro(conflict(1,1,change(t=>le(2,t),p,1,'hyp','hyp'),refl(1)))
const lower=invoke([k,z],[P(p,k,z)],le(mul(p,k),z),[e,x],['hyp'],apply('nat_mul_le_pow',[p],[pn]))
const twoD=convert(s(s(d)),mul(2,d),add(d,2),add(d,d),plus(d,d,2,d,refl(d),'hyp'))
const upper2=dvdLE(x,s(d),'hyp',intro(mp(eq(0,s(d)),ne(0,s(d),posSucc(d)),sym())))
const bad=conflict(s(d),x,ltLe(s(d),mul(2,d),x,twoD,trans(mul(2,d),mul(p,e),x,times(2,p,d,e,'hyp',notLt(e,d)),lower)),upper2)
lemma('scope_vonstaudt_factor_exponent_bound',[p,d,e,x],[le(2,p),le(2,d),P(p,e,x),dvd(x,s(d))],lt(e,d),['dne',intro(bad)])
const product=(p,n,e,q)=>{const u=v('power');return ex(u,and(P(p,e,u),eq(mul(u,q),n)))}
const parts=(p,n,e,q)=>[imp(le(p,1),eq(e,0)),imp(eq(n,0),eq(e,0)),product(p,n,e,q),impl(lt(1,p),neg(eq(n,0)),neg(dvd(p,q)))]
const joint=(p,n,e,q)=>conj(...parts(p,n,e,q));const valuation=(p,n,e)=>{const q=v('unit');return ex(q,joint(p,n,e,q))}
const fac=(n,p,e)=>and(imp(Pr(p),valuation(p,n,e)),imp(neg(Pr(p)),eq(e,0)))
const [q,u]=vars('unit power')
lemma('scope_vonstaudt_factorization_bound',[p,d,e],[Pr(p),le(2,d),fac(s(d),p,e)],lt(e,d),
 obtain(q,joint(p,s(d),e,q),mp(Pr(p),left(imp(neg(Pr(p)),eq(e,0))),'hyp'),unpack(parts(p,s(d),e,q),'hyp',
 obtain(u,and(P(p,e,u),eq(mul(u,q),s(d))),'hyp',unpack([P(p,e,u),eq(mul(u,q),s(d))],'hyp',
 apply('scope_vonstaudt_factor_exponent_bound',[p,d,e,u],[bound(p),'hyp','hyp',witness(q,'hyp')]))))))
const proof=request('scope_vonstaudt_factorization_bound'),task=['pa',proof[1],'?']
const w=prover([]);try{console.log('bytes',JSON.stringify(proof).length);const r=await w.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log(JSON.stringify((r.trial.issues??[]).map(({goal,path,reason})=>({goal,path,reason}))));process.exitCode=1}else{saveResult(r,process.argv[2]);console.log('actual checked',r.evidence.sha256)}}finally{await w.close()}
