import '../../tools/proofs.mjs'
import {vars,s,add,mul,eq,le,lt,neg,imp,and,ex,lemma,apply,use,request,both,intro,mp,left,right,via,sym,congr,obtain,witness,have,cases,absurd} from '../../tools/calculus.mjs'
import {refl,zero,ltLe,weaken,ne,posSucc,trans,change,notLe,notLt,opposite,fromEq,eqLE,leLt,timesLt,posMul} from '../../tools/order.mjs'
import {coprime as C} from '../../tools/graphs.mjs'
import {pos,iff} from '../../tools/divisibility.mjs'
import {commonOne,selfDvd,dvdZero} from '../../tools/euclid.mjs'
import {arithmeticFor} from '../../tools/natural.mjs'
import {prover,saveResult} from '../../tools/prover.mjs'
import {mkdirSync,readFileSync,writeFileSync,existsSync} from 'node:fs'
import {join,dirname} from 'node:path'
import {fileURLToPath} from 'node:url'
import assert from 'node:assert/strict'
const [a,b,d,e,g,h,p,q,u,v,t,k]=vars('raw1 raw2 rawden1 rawden2 factor1 factor2 reducednum1 reducedden1 reducednum2 reducedden2 rewrite temp')
const rows=[]
function L(id,xs,hs,goal,proof){lemma(id,xs,hs,goal,proof);rows.push(id)}
const prodEq=(g,a,b)=>via(mul(g,a),'ring',mul(g,b),'hyp','ring')
const lessContr=(a,b,g,e)=>intro(mp(eq(mul(a,g),mul(b,g)),ne(mul(a,g),mul(b,g),timesLt(a,b,g,g,'hyp','hyp',refl(g))),e))
L('rat_norm_mul_cancel',[g,a,b],[lt(0,g),eq(mul(g,a),mul(g,b))],eq(a,b),eqLE(a,b,notLt(b,a,lessContr(b,a,g,sym(prodEq(g,a,b)))),notLt(a,b,lessContr(a,b,g,prodEq(g,a,b)))))
const scaledLeft=mul(mul(g,h),mul(p,v)),scaledRight=mul(mul(g,h),mul(u,q)),rawLeft=mul(a,e),rawRight=mul(b,d),normLeft=mul(p,v),normRight=mul(u,q)
const l=via(mul(mul(g,p),mul(h,v)),'ring',mul(a,mul(h,v)),congr(t,mul(t,mul(h,v)),mul(g,p),a),congr(t,mul(a,t),mul(h,v),e))
const r=via(mul(mul(h,u),mul(g,q)),'ring',mul(b,mul(g,q)),congr(t,mul(t,mul(g,q)),mul(h,u),b),congr(t,mul(b,t),mul(g,q),d))
const hs=[lt(0,g),lt(0,h),eq(mul(g,p),a),eq(mul(g,q),d),eq(mul(h,u),b),eq(mul(h,v),e)]
L('rat_norm_scaled_eq',[a,d,b,e,g,h,p,q,u,v],hs,iff(eq(rawLeft,rawRight),eq(normLeft,normRight)),both(
  intro(apply('rat_norm_mul_cancel',[mul(g,h),normLeft,normRight],[posMul(g,h,'hyp','hyp'),via(rawLeft,l,rawRight,'hyp',sym(r))])),
  intro(via(scaledLeft,sym(l),scaledRight,congr(t,mul(mul(g,h),t),normLeft,normRight),r))))
const de=apply('dvd_antisymm',[q,v],[apply('coprime_fraction_dvd',[q,p,u,v],[apply('coprime_symm',[p,q]),via(mul(u,q),'ring',sym())]),apply('coprime_fraction_dvd',[v,u,p,q],[apply('coprime_symm',[u,v]),via(mul(p,v),'ring','hyp')])])
const pd=via(mul(p,v),congr(t,mul(p,t),q,v,de),'hyp')
L('rat_norm_reduced_unique',[p,q,u,v],[C(p,q),C(u,v),lt(0,q),lt(0,v),eq(normLeft,normRight)],and(eq(p,u),eq(q,v)),both(
  apply('rat_norm_mul_cancel',[q,p,u],['hyp',via(mul(p,q),'ring',mul(u,q),pd,'ring')]),de))
const crossIff=apply('rat_norm_scaled_eq',[a,d,b,e,g,h,p,q,u,v])
const reduced=[C(p,q),C(u,v),lt(0,q),lt(0,v)]
L('rat_norm_cross_iff',[a,d,b,e,g,h,p,q,u,v],[...hs,...reduced],iff(eq(rawLeft,rawRight),and(eq(p,u),eq(q,v))),both(
  intro(apply('rat_norm_reduced_unique',[p,q,u,v],[...reduced.map(()=>'hyp'),mp(eq(rawLeft,rawRight),left(imp(eq(normLeft,normRight),eq(rawLeft,rawRight)),crossIff))])),
  intro(mp(eq(normLeft,normRight),right(imp(eq(rawLeft,rawRight),eq(normLeft,normRight)),crossIff),via(mul(u,v),congr(t,mul(t,v),p,u,left(eq(q,v))),congr(t,mul(u,t),v,q,sym(right(eq(p,u)))))))))
L('rat_norm_zero_branch',[d,p,q],[eq(d,0),imp(eq(d,0),and(eq(p,0),eq(q,1)))],and(eq(p,0),eq(q,1)),mp(eq(d,0),'hyp','hyp'))
const root=dirname(fileURLToPath(import.meta.url)),out=join(root,'receipts');mkdirSync(out,{recursive:true})
const selected=process.argv.slice(2),active=rows.filter(id=>!selected.length||selected.includes(id))
for(const id of active){const draft=request(id),task=[draft[0],draft[1],'?'],pin=join(root,'pins',id+'.json');mkdirSync(dirname(pin),{recursive:true});if(!existsSync(pin))writeFileSync(pin,JSON.stringify(task)+'\n',{flag:'wx'});else assert.deepEqual(JSON.parse(readFileSync(pin,'utf8')),task,'Immutable '+id);assert.ok(arithmeticFor(task[1]),id+' no arithmetic sidecar')}
const worker=prover([])
try{for(const id of active){if(existsSync(join(out,id,'evidence.json'))){console.log(id+' already verified');continue}const draft=request(id),task=JSON.parse(readFileSync(join(root,'pins',id+'.json'),'utf8')),result=await worker.verify(task,draft);if(!result.ok){console.error(id,JSON.stringify(result.trial.issues?.map(i=>({path:i.path,reason:i.reason,goal:i.goal,claim:i.claim}))));continue}assert.ok(result.kernel&&result.summary.standalone&&result.summary.theory==='pa'&&result.summary.arithmetic);const saved=saveResult(result,join(out,id));console.log(id+' verified '+saved.zeroAxiomDeclarations.length)}}finally{await worker.close()}