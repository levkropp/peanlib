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
const E=declareRel('scope_double_even',[],(i,f)=>eq(f,mul(2,s(i))),(i,f,b)=>obtain(f,eq(f,mul(2,s(i))),witness(mul(2,s(i))),b),(i,f,h,p,q)=>via(mul(2,s(i)),p,sym(q)))
const O=declareRel('scope_double_odd',[],(i,f)=>eq(f,s(mul(2,s(i)))),(i,f,b)=>obtain(f,eq(f,s(mul(2,s(i)))),witness(s(mul(2,s(i)))),b),(i,f,h,p,q)=>via(s(mul(2,s(i))),p,sym(q)))
const [n,d,p,f,d0,p0,f0,e,o,x,e0,o0,x0,x1,u,w,r]=vars('n d p f prevD prevP prevF even odd fact evenPrev oddPrev factPrev factMid u w r')
const readG=(key,G,i,x,b)=>obtain(x,G(i,x),spec(u,ex(w,G(u,w)),i,use(key+'_total')),b)
const pv=(n,d,p,f)=>eq(d,mul(p,f));const pc=n=>every([d,p,f],impl(E(n,d),P(2,n,p),F(n,f),pv(n,d,p,f)))
const pbase=gens([d,p,f],intros(3,via(1,apply('scope_double_even_at_zero',[d]),sym(rw(p,1,apply('power_at_zero',[2,p]),rw(f,1,apply('factorial_at_zero',[f]),'ring'))))))
const pd=apply('scope_double_even_at_succ',[n,d0,d,mul(2,s(n))],['hyp','hyp','rfl']),pp=apply('power_at_succ',[2,n,p0,p]),pf=apply('factorial_at_succ',[n,f0,f])
const pIH=invoke([u,w,r],[E(n,u),P(2,n,w),F(n,r)],pv(n,u,w,r),[d0,p0,f0],['hyp','hyp','hyp'],'hyp')
const pstep=via(mul(mul(2,s(n)),d0),pd,mul(mul(2,s(n)),mul(p0,f0)),rw(d0,mul(p0,f0),pIH),mul(mul(p0,2),mul(s(n),f0)),'ring',sym(rw(p,mul(p0,2),pp,rw(f,mul(s(n),f0),pf,'ring'))))
lemma('scope_double_even_pow',[],[],all(n,pc(n)),induct(n,pbase,gens([d,p,f],intros(3,readG('scope_double_even',E,n,d0,readPower(2,n,p0,readFact(n,f0,pstep)))))))
const fc=n=>{const [a,b,c]=vars('pairE pairO pairF');return every([a,b,c],impl(E(n,a),O(n,b),F(s(mul(2,n)),c),eq(c,mul(a,b))))}
const fone=apply('nat_factorial_one',[x],[change(t=>F(t,x),s(mul(2,0)),1,'ring','hyp')])
const fbase=gens([e,o,x],intros(3,via(1,fone,sym(rw(e,1,apply('scope_double_even_at_zero',[e]),rw(o,1,apply('scope_double_odd_at_zero',[o]),'ring'))))))
const fe=apply('scope_double_even_at_succ',[n,e0,e,mul(2,s(n))],['hyp','hyp','rfl']);const fo=apply('scope_double_odd_at_succ',[n,o0,o,s(mul(2,s(n)))],['hyp','hyp','rfl']);
const fmid=apply('factorial_at_succ',[s(mul(2,n)),x0,x1]);const fend=apply('factorial_at_succ',[s(s(mul(2,n))),x1,x],['hyp',change(t=>F(t,x),s(mul(2,s(n))),s(s(s(mul(2,n)))),'ring','hyp')]);
const fIH=invoke([u,w,r],[E(n,u),O(n,w),F(s(mul(2,n)),r)],eq(r,mul(u,w)),[e0,o0,x0],['hyp','hyp','hyp'],'hyp')
const fstep=via(mul(s(s(s(mul(2,n)))),x1),fend,mul(s(s(s(mul(2,n)))),mul(s(s(mul(2,n))),x0)),rw(x1,mul(s(s(mul(2,n))),x0),fmid),mul(s(s(s(mul(2,n)))),mul(s(s(mul(2,n))),mul(e0,o0))),rw(x0,mul(e0,o0),fIH),mul(mul(mul(2,s(n)),e0),mul(s(mul(2,s(n))),o0)),'ring',sym(rw(e,mul(mul(2,s(n)),e0),fe,rw(o,mul(s(mul(2,s(n))),o0),fo,'ring'))))
lemma('scope_double_fact_odd',[],[],all(n,fc(n)),induct(n,fbase,gens([e,o,x],intros(3,readG('scope_double_even',E,n,e0,readG('scope_double_odd',O,n,o0,readFact(s(mul(2,n)),x0,readFact(s(s(mul(2,n))),x1,fstep))))))))
const evenFactPrev=invoke([u,w,r],[E(n,u),O(n,w),F(s(mul(2,n)),r)],eq(r,mul(u,w)),[e0,o,x0],['hyp','hyp','hyp'],spec(u,fc(u),n,use('scope_double_fact_odd')))
const evenFe=apply('scope_double_even_at_succ',[n,e0,e,mul(2,s(n))],['hyp','hyp','rfl']);const evenFx=apply('factorial_at_succ',[s(mul(2,n)),x0,x]);
const evenProof=readG('scope_double_even',E,n,e0,readFact(s(mul(2,n)),x0,via(mul(s(s(mul(2,n))),x0),evenFx,mul(s(s(mul(2,n))),mul(e0,o)),rw(x0,mul(e0,o),evenFactPrev),mul(mul(mul(2,s(n)),e0),o),'ring',sym(rw(e,mul(mul(2,s(n)),e0),evenFe,'ring')))))
lemma('scope_double_fact_even',[n,e,o,x],[E(s(n),e),O(n,o),F(s(s(mul(2,n))),x)],eq(x,mul(e,o)),evenProof)
const keys=['beta_append','factorial_total','power_total','scope_double_even_total','scope_double_odd_total','scope_double_even_pow','scope_double_fact_odd','scope_double_fact_even','nat_even_or_odd_witness'];const form=k=>{const r=entries.get(k);return every(r.xs,impl(...r.hs,r.goal))};const pk=ks=>ks.length===1?use(ks[0]):both(use(ks[0]),pk(ks.slice(1)));const id='scope_double_factorial';lemma(id,[],[],conj(...keys.map(form)),pk(keys));
if(process.argv.includes('--debug')){const r=request(id),p=[2,1,56,2,1,1,1,1,1,1,2,2,2];for(let i=3;i<=p.length;i++){const v=p.slice(0,i).reduce((t,j)=>t?.[j],r);console.log(i,JSON.stringify(v).slice(0,1200))};process.exit(0)}
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover([]);try{const proof=request(id),res=await worker.verify([...proof.slice(0,2),'?'],proof);if(!res.ok){console.log(JSON.stringify(res.trial.issues?.map(({reason,path})=>({reason,path}))));process.exitCode=1}else{const rec=saveResult(res,join(out,id));console.log(id,rec.arithmetic?.statement??'NEGATIVE ONLY')}}finally{await worker.close()}
