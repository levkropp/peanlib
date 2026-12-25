import '../tools/proofs.mjs'
import {vars,v,s,add,mul,eq,lt,le,impl,imp,and,conj,all,every,ex,exists,gen,gens,intro,intros,mp,ap,pack,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr,entries,request} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,prev,succLe,opposite,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelLt,cancelMulLt,posSucc,posPred,posMul} from '../tools/order.mjs'
import {cells} from '../tools/sequence.mjs'
import {readEntry,sameEntry} from '../tools/entry.mjs'
import {appendCode,copyEntry} from '../tools/append.mjs'
import {readBack} from '../tools/tabulate.mjs'
import {power as P,factorial as F,sub,recurrence} from '../tools/graphs.mjs'
import {readFact,sameFact,readPower,samePower} from '../tools/recursion.mjs'
import {readSub} from '../tools/log-division.mjs'
import {sumPower} from '../tools/power.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {mkdirSync} from 'node:fs'
import {join,resolve} from 'node:path'
import assert from 'node:assert/strict'

function factorGraph(H,n,z){return recurrence(n,z,1,(i,x,write)=>{const f=v('factorChoice');return all(f,imp(H(i,f),write(mul(f,x))))})}
function declareRel(key,params,H,readFactor,sameFactor){
 const G=(n,z)=>factorGraph(H,n,z)
 const [a,b,c,d,x,y,z,n,i,j,u,w,p,q,r,t,f,h]=vars('code stride newCode newStride value second result length i j u w p q r replacement factor chosen')
 const S=cells(a,b),T=cells(c,d)
 const next=(S,i,x)=>{const fv=v('nextFactor');return all(fv,imp(H(i,fv),S(s(i),mul(fv,x))))}
 const rule=(S,n)=>every([i,u],impl(lt(i,n),S(i,u),next(S,i,u)))
 const pieces=(S,n,x)=>[S(0,1),rule(S,n),S(n,x)]
 const open=(n,x,body,proof='hyp')=>{const fs=pieces(S,n,x);return obtainAll([a,b],conj(...fs),proof,unpack(fs,'hyp',body))}
 const at=(n,i,u,p,h)=>invoke([j,w],[lt(j,n),S(j,w)],next(S,j,w),[i,u],[p,h])
 const readNext=(n,i,u,f,p,h,k='hyp')=>invoke([t],[H(i,t)],S(s(i),mul(t,u)),[f],[k],at(n,i,u,p,h))
 const copy=(i,u,p,h)=>copyEntry(a,b,c,d,s(n),i,u,p,h)
 const initial=both(witness(0),witness(0)),base=gens([i,u],intros(2,absurd(conflict(i,0,'hyp',zero(i)))))
 lemma(key+'_start',params,[],G(0,1),witnesses([1,1],pack(initial,base,initial)))
 lemma(key+'_at_zero',[...params,z],[G(0,z)],eq(z,1),open(0,z,sameEntry(a,b,0,z,1)))
 const eqU=sameEntry(c,d,n,x,u,copy(n,x,refl(s(n))),change(t=>T(t,u),i,n,'hyp','hyp'))
 const sameH=sameFactor(n,f,h,'hyp',change(t=>H(t,h),i,n,'hyp','hyp'))
 const lastRow=change(t=>T(s(i),t),mul(f,x),mul(h,u),via(mul(h,x),rw(f,h,sameH),rw(x,u,eqU)),change(t=>T(s(t),mul(f,x)),n,i,sym(),'hyp'))
 const last=gen(h,intro(lastRow))
 const old=readBack(a,b,c,d,s(n),i,u)
 const prev=have(lt(i,n),strict(i,n,unsucc(i,n)),gen(h,intro(copy(s(i),mul(h,u),succLe(s(i),n),readNext(n,i,u,h,'hyp',old)))))
 const extended=gens([i,u],intros(2,cases(next(T,i,u),eq(i,n),last,prev)))
 lemma(key+'_step',[...params,n,x,f],[G(n,x),H(n,f)],G(s(n),mul(f,x)),open(n,x,appendCode(a,b,s(n),mul(f,x),c,d,witnesses([c,d],pack(copy(0,1,posSucc(n)),extended,'hyp')))))
 lemma(key+'_total',params,[],all(n,ex(x,G(n,x))),induct(n,witness(1,use(key+'_start',...params)),obtain(x,G(n,x),'hyp',readFactor(n,f,witness(mul(f,x),apply(key+'_step',[...params,n,x,f]))))))
 const prefix=gens([i,u],intros(2,at(s(n),i,u,ltLe(i,n,s(n),'hyp',use('le_succ',n)))))
 const earlier=witnesses([a,b],pack('hyp',prefix,'hyp'))
 const end=sameEntry(a,b,s(n),z,mul(f,x),'hyp',readNext(s(n),n,x,f,refl(s(n)),'hyp'))
 const split=(n,z,x,f)=>and(G(n,x),eq(z,mul(f,x)))
 lemma(key+'_peel',[...params,n,z,f],[G(s(n),z),H(n,f)],ex(x,split(n,z,x,f)),open(s(n),z,obtain(x,S(n,x),readEntry(a,b,n),witness(x,both(earlier,end)))))
 const peel=(z,u,body)=>obtain(u,split(n,z,u,f),apply(key+'_peel',[...params,n,z,f]),body)
 const single=n=>every([x,y],impl(G(n,x),G(n,y),eq(x,y)))
 const start=via(1,apply(key+'_at_zero',[...params,x]),sym(apply(key+'_at_zero',[...params,y])))
 const ih=invoke([p,q],[G(n,p),G(n,q)],eq(p,q),[u,w],[left(eq(x,mul(f,u))),left(eq(y,mul(f,w)))])
 const same=via(mul(f,u),right(G(n,u)),mul(f,w),congr(t,mul(f,t),u,w,ih),sym(right(G(n,w))))
 const uniq=d=>gens([x,y],intros(2,d))
 lemma(key+'_unique',params,[],all(n,single(n)),induct(n,uniq(start),uniq(readFactor(n,f,peel(x,u,peel(y,w,same))))))
 lemma(key+'_at_succ',[...params,n,x,y,f],[G(n,x),G(s(n),y),H(n,f)],eq(y,mul(f,x)),ap(use(key+'_unique',...params,s(n),y,mul(f,x)),[G(s(n),y)],[G(s(n),mul(f,x)),apply(key+'_step',[...params,n,x,f])]))
 return G
}
const m=v('start')
const A=declareRel('scope_rise_prod',[m],(i,f)=>eq(f,add(m,i)),(i,f,b)=>obtain(f,eq(f,add(m,i)),witness(add(m,i)),b),(i,f,h,p,q)=>via(add(m,i),p,sym(q)))
const D=declareRel('scope_fall_prod',[m],(i,f)=>sub(m,i,f),(i,f,b)=>readSub(m,i,f,b),(i,f,h,p,q)=>apply('sub_unique',[m,i,f,h],[p,q]))
const SF=declareRel('scope_superfact',[],(i,f)=>F(s(i),f),(i,f,b)=>readFact(s(i),f,b),(i,f,h,p,q)=>sameFact(s(i),f,h,p,q))
const Odd=declareRel('scope_oddfact',[],(i,f)=>F(s(mul(2,i)),f),(i,f,b)=>readFact(s(mul(2,i)),f,b),(i,f,h,p,q)=>sameFact(s(mul(2,i)),f,h,p,q))
const [n,sv,ov,pv,fv,s0,s1,o0,p0,f0,fo,fe,u,w,q,r]=vars('mainN super odd pow fact superPrev superMid oddPrev powPrev factPrev oddFactor evenFactor u w q r')
const result=(s,o,p,f)=>eq(s,mul(mul(mul(o,o),p),f));const claim=n=>every([sv,ov,pv,fv],impl(SF(mul(2,n),sv),Odd(n,ov),P(2,n,pv),F(n,fv),result(sv,ov,pv,fv)))
const zS=apply('scope_superfact_at_zero',[sv],[change(t=>SF(t,sv),mul(2,0),0,'ring','hyp')]),zO=apply('scope_oddfact_at_zero',[ov]),zP=apply('power_at_zero',[2,pv]),zF=apply('factorial_at_zero',[fv]);
const base=gens([sv,ov,pv,fv],intros(4,via(1,zS,rw(ov,1,zO,rw(pv,1,zP,rw(fv,1,zF,'ring'))))))
const useIH=invoke([u,w,q,r],[SF(mul(2,n),u),Odd(n,w),P(2,n,q),F(n,r)],result(u,w,q,r),[s0,o0,p0,f0],['hyp','hyp','hyp','hyp'],'hyp')
const es1=apply('scope_superfact_at_succ',[mul(2,n),s0,s1,fo])
const es2=apply('scope_superfact_at_succ',[s(mul(2,n)),s1,sv,fe],['hyp',change(t=>SF(t,sv),mul(2,s(n)),s(s(mul(2,n))),'ring','hyp'),'hyp'])
const eo=apply('scope_oddfact_at_succ',[n,o0,ov,fo])
const ep=apply('power_at_succ',[2,n,p0,pv])
const ef=apply('factorial_at_succ',[n,f0,fv])
const efe=apply('factorial_at_succ',[s(mul(2,n)),fo,fe])
const indEq=via(mul(fe,s1),es2,mul(fe,mul(fo,s0)),rw(s1,mul(fo,s0),es1),mul(mul(s(s(mul(2,n))),fo),mul(fo,s0)),rw(fe,mul(s(s(mul(2,n))),fo),efe),mul(mul(s(s(mul(2,n))),fo),mul(fo,mul(mul(mul(o0,o0),p0),f0))),rw(s0,mul(mul(mul(o0,o0),p0),f0),useIH),mul(mul(mul(mul(fo,o0),mul(fo,o0)),mul(p0,2)),mul(s(n),f0)),'ring',sym(rw(ov,mul(fo,o0),eo,rw(pv,mul(p0,2),ep,rw(fv,mul(s(n),f0),ef,'ring')))))
const readG=(key,G,i,x,b)=>obtain(x,G(i,x),spec(u,ex(w,G(u,w)),i,use(key+'_total')),b)
const inner=readG('scope_superfact',SF,mul(2,n),s0,readG('scope_superfact',SF,s(mul(2,n)),s1,readG('scope_oddfact',Odd,n,o0,readPower(2,n,p0,readFact(n,f0,readFact(s(mul(2,n)),fo,readFact(s(s(mul(2,n))),fe,indEq)))))))
lemma('scope_superfact_even',[],[],all(n,claim(n)),induct(n,base,gens([sv,ov,pv,fv],intros(4,inner))))
const keys=['beta_append','factorial_total','scope_rise_prod_total','scope_fall_prod_total','scope_superfact_total','scope_oddfact_total','power_total','scope_superfact_even'];const form=k=>{const r=entries.get(k);return every(r.xs,impl(...r.hs,r.goal))};const pk=ks=>ks.length===1?use(ks[0]):both(use(ks[0]),pk(ks.slice(1)));const id='scope_factorial_range';lemma(id,[],[],conj(...keys.map(form)),pk(keys));
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover([]);try{const proof=request(id),res=await worker.verify([...proof.slice(0,2),'?'],proof);if(!res.ok){console.log(JSON.stringify(res.trial.issues?.map(({reason,path})=>({reason,path}))));process.exitCode=1}else{const rec=saveResult(res,join(out,id));console.log(id,rec.arithmetic?.statement??'NEGATIVE ONLY')}}finally{await worker.close()}
