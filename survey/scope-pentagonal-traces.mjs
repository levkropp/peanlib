import '../tools/proofs.mjs'
import {entries,vars,s,add,mul,eq,lt,le,neg,impl,conj,all,every,ex,intro,mp,both,lemma,apply,use,request,via,rw,sym,invoke,obtain,gen,induct,spec,cases,witness,absurd} from '../tools/calculus.mjs'
import {refl,zero,change,convert,strict,opposite,conflict,trans,ne,posSucc,notLe,cancelMulLt,ltLe,weaken} from '../tools/order.mjs'
import {division as D} from '../tools/graphs.mjs'
import {sameQ} from '../tools/division.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {mkdirSync} from 'node:fs'
import {join,resolve} from 'node:path'
const [t,u,q,r,z,k,x,y,w,ii,qq]=vars('positiveIndex negativeIndex value remainder witness gap first second extra instIndex totalValue')
const NP=t=>mul(s(t),add(mul(3,t),2)),NM=t=>mul(s(t),add(mul(3,t),4))
const castLt=(a,b,x,y,pr)=>change(v=>lt(v,b),x,a,'ring',change(v=>lt(x,v),y,b,'ring',pr))
const P=(t,x)=>eq(mul(2,x),NP(t)),M=(t,x)=>eq(mul(2,x),NM(t))
for(const [tag,graph,num,delta,start] of [['pos',P,NP,4,1],['neg',M,NM,5,2]]){
 const shift=add(qq,add(mul(3,t),delta))
 const ih=obtain(qq,graph(t,qq),'hyp',witness(shift,via(add(mul(2,qq),mul(2,add(mul(3,t),delta))),'ring',add(num(t),mul(2,add(mul(3,t),delta))),rw(mul(2,qq),num(t),'hyp'),'ring')))
 lemma('scope_pent_'+tag+'_total',[],[],all(t,ex(qq,graph(t,qq))),induct(t,witness(start,'ring'),ih))
 const total=spec(ii,ex(qq,graph(ii,qq)),t,use('scope_pent_'+tag+'_total'))
 const exact=both(posSucc(1),via(mul(2,z),'ring','hyp'))
 const eqQ=sameQ(num(t),2,q,r,z,0,'hyp',exact)
 lemma('scope_pent_'+tag+'_division',[t,q,r],[D(num(t),2,q,r)],graph(t,q),obtain(z,graph(t,z),total,change(v=>graph(t,v),z,q,sym(eqQ),'hyp')))
 const eqMul=change(v=>lt(v,mul(2,y)),num(t),mul(2,x),sym(),'hyp')
 const diff=(c)=>add(add(mul(6,mul(t,s(k))),mul(3,mul(k,s(k)))),add(mul(c,k),c-1))
 const numeratorLT=obtain(k,eq(add(s(t),k),u),'hyp',change(v=>lt(num(t),num(v)),add(s(t),k),u,'hyp',witness(diff(tag==='pos'?8:10),'ring')))
 const dblLt=change(v=>lt(v,mul(2,y)),num(t),mul(2,x),sym('hyp'),change(v=>lt(num(t),v),num(u),mul(2,y),sym('hyp'),numeratorLT))
 const mulLt=castLt(mul(x,2),mul(y,2),mul(2,x),mul(2,y),dblLt)
 lemma('scope_pent_'+tag+'_strict',[t,u,x,y],[lt(t,u),graph(t,x),graph(u,y)],lt(x,y),cancelMulLt(x,y,2,mulLt))
 const numPositive=witness(add(add(mul(3,mul(t,t)),mul(tag==='pos'?5:7,t)),tag==='pos'?1:3),'ring')
 const pos2=change(v=>lt(0,v),num(t),mul(2,x),sym('hyp'),numPositive)
 lemma('scope_pent_'+tag+'_positive',[t,x],[graph(t,x)],lt(0,x),cancelMulLt(0,x,2,castLt(mul(0,2),mul(x,2),0,mul(2,x),pos2)))
}
const ltCross=(a,b,numA,numB,hp,hn,diff)=>cancelMulLt(a,b,2,castLt(mul(a,2),mul(b,2),mul(2,a),mul(2,b),change(v=>lt(v,mul(2,b)),numA,mul(2,a),sym(hp),change(v=>lt(numA,v),numB,mul(2,b),sym(hn),witness(diff,'ring')))))
lemma('scope_pent_pos_neg',[t,x,y],[P(t,x),M(t,y)],lt(x,y),ltCross(x,y,NP(t),NM(t),'hyp','hyp',add(mul(2,t),1)))
lemma('scope_pent_neg_next',[t,x,y],[M(t,x),P(s(t),y)],lt(x,y),ltCross(x,y,NM(t),NP(s(t)),'hyp','hyp',add(mul(4,t),5)))
const totalP=(t,w,body)=>obtain(w,P(t,w),spec(ii,ex(q,P(ii,q)),t,use('scope_pent_pos_total')),body)
const crossSame=apply('scope_pent_pos_neg',[t,x,y],['hyp',change(v=>M(v,y),u,t,sym(),'hyp')])
const crossBefore=totalP(u,w,trans(s(x),w,y,apply('scope_pent_pos_strict',[t,u,x,w],[strict(t,u,'hyp','hyp'),'hyp','hyp']),weaken(w,y,apply('scope_pent_pos_neg',[u,w,y]))))
const crossAfter1=apply('scope_pent_neg_next',[u,y,x],['hyp',change(v=>P(v,x),t,s(u),'hyp','hyp')])
const crossAfter2=totalP(s(u),w,trans(s(y),w,x,apply('scope_pent_neg_next',[u,y,w]),weaken(w,x,apply('scope_pent_pos_strict',[s(u),t,w,x],[strict(s(u),t,notLe(t,u),intro(mp(eq(t,s(u)),'hyp',sym()))),'hyp','hyp']))))
const after=cases(neg(eq(x,y)),eq(t,s(u)),intro(mp(eq(y,x),ne(y,x,crossAfter1),sym())),intro(mp(eq(y,x),ne(y,x,crossAfter2),sym())))
const before=cases(neg(eq(x,y)),eq(t,u),ne(x,y,crossSame),ne(x,y,crossBefore))
lemma('scope_pent_disjoint',[t,u,x,y],[P(t,x),M(u,y)],neg(eq(x,y)),cases(neg(eq(x,y)),le(t,u),before,after))
const ids=['scope_pent_pos_division','scope_pent_neg_division','scope_pent_pos_strict','scope_pent_neg_strict','scope_pent_pos_positive','scope_pent_neg_positive','scope_pent_pos_neg','scope_pent_neg_next','scope_pent_disjoint']
const F=id=>{const r=entries.get(id);return every(r.xs,impl(...r.hs,r.goal))}
function pack(ps){return ps.length===1?ps[0]:both(ps[0],pack(ps.slice(1)))}
const id='scope_pentagonal';lemma(id,[],[],conj(...ids.map(F)),pack(ids.map(x=>use(x))))
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover([])
try{const proof=request(id),task=[...proof.slice(0,2),'?'];const result=await worker.verify(task,proof);if(!result.ok){console.log(JSON.stringify(result.trial.issues.map(({reason,path,goal})=>({reason,path,goal}))));process.exitCode=1}else{const rec=saveResult(result,join(out,id));console.log(id,rec.arithmetic?.statement??'NEGATIVE ONLY')}}finally{await worker.close()}
