import '../../tools/proofs.mjs'
import {vars,s,add,mul,eq,le,lt,neg,imp,and,ex,lemma,apply,use,request,both,intro,mp,left,right,via,sym,congr,obtain,witness,have,cases,absurd} from '../../tools/calculus.mjs'
import {refl,zero,ltLe,weaken,ne,posSucc,trans,change,notLe,notLt,opposite,fromEq,eqLE,leLt,conflict} from '../../tools/order.mjs'
import {coprime as C} from '../../tools/graphs.mjs'
import {pos,iff} from '../../tools/divisibility.mjs'
import {commonOne,selfDvd,dvdZero} from '../../tools/euclid.mjs'
import {arithmeticFor} from '../../tools/natural.mjs'
import {prover,saveResult} from '../../tools/prover.mjs'
import {mkdirSync,readFileSync,writeFileSync,existsSync} from 'node:fs'
import {join,dirname} from 'node:path'
import {fileURLToPath} from 'node:url'
import assert from 'node:assert/strict'
const [p,n,d,q,m,e,u,a,b]=vars('positive negative denominator second_positive second_negative second_den rewrite left right')
const rows=[]
function L(id,xs,hs,goal,proof){lemma(id,xs,hs,goal,proof);rows.push(id)}
const x=add(mul(p,e),mul(m,d)),y=add(mul(n,e),mul(q,d))
L('rat_cross_strict_order',[p,n,d,q,m,e],[],iff(lt(x,y),and(le(x,y),neg(le(y,x)))),both(intro(both(weaken(x,y),intro(conflict(x,y,'hyp','hyp')))),intro(notLe(y,x,right(le(x,y))))))
const transport=(rel,a,b,x,y,k='hyp')=>change(u=>rel(x,u),b,y,'ring',change(u=>rel(u,b),a,x,'ring',k))
function equiv(id,xs,rel,a,b,x,y){L(id,xs,[],iff(rel(a,b),rel(x,y)),both(intro(transport(rel,a,b,x,y)),intro(transport(rel,x,y,a,b))))}
const zl=add(mul(p,1),mul(0,d)),zr=add(mul(n,1),mul(0,d))
equiv('rat_num_neg_cross',[p,n,d],lt,add(p,0),add(n,0),zl,zr)
equiv('rat_num_nonpos_cross',[p,n,d],le,add(p,0),add(n,0),zl,zr)
const reverseL=add(mul(0,d),mul(n,1)),reverseR=add(mul(0,d),mul(p,1))
equiv('rat_num_pos_cross',[p,n,d],lt,add(0,n),add(0,p),reverseL,reverseR)
const oneR=add(mul(n,1),mul(1,d))
equiv('rat_num_lt_den_cross',[p,n,d],lt,add(p,0),add(n,d),zl,oneR)
equiv('rat_num_le_den_cross',[p,n,d],le,add(p,0),add(n,d),zl,oneR)
const nnl=add(mul(p,e),mul(0,d)),nnr=add(mul(0,e),mul(q,d))
equiv('nnrat_lt_cross',[p,d,q,e],lt,nnl,nnr,mul(p,e),mul(q,d))
equiv('nnrat_le_cross',[p,d,q,e],le,nnl,nnr,mul(p,e),mul(q,d))
L('nnrat_nonpos_zero',[a,d],[C(a,d),le(a,0)],and(eq(a,0),eq(d,1)),have(eq(a,0),eqLE(a,0,'hyp',zero(a)),both('hyp',commonOne(a,d,d,witness(0,via(0,'ring',sym())),selfDvd(d)))))
L('nnrat_nonnegative',[p,d],[],le(add(mul(0,d),mul(0,1)),add(mul(0,d),mul(p,1))),transport(le,0,p,add(mul(0,d),mul(0,1)),add(mul(0,d),mul(p,1)),zero(p)))
const root=dirname(fileURLToPath(import.meta.url)),out=join(root,'receipts');mkdirSync(out,{recursive:true})
const selected=process.argv.slice(2),active=rows.filter(id=>!selected.length||selected.includes(id))
for(const id of active){const draft=request(id),task=[draft[0],draft[1],'?'],pin=join(root,'pins',id+'.json');mkdirSync(dirname(pin),{recursive:true});if(!existsSync(pin))writeFileSync(pin,JSON.stringify(task)+'\n',{flag:'wx'});else assert.deepEqual(JSON.parse(readFileSync(pin,'utf8')),task,'Immutable '+id);assert.ok(arithmeticFor(task[1]),id+' no arithmetic sidecar')}
const worker=prover([])
try{for(const id of active){if(existsSync(join(out,id,'evidence.json'))){console.log(id+' already verified');continue}const draft=request(id),task=JSON.parse(readFileSync(join(root,'pins',id+'.json'),'utf8')),result=await worker.verify(task,draft);if(!result.ok){console.error(id,JSON.stringify(result.trial.issues?.map(i=>({path:i.path,reason:i.reason,goal:i.goal,claim:i.claim}))));continue}assert.ok(result.kernel&&result.summary.standalone&&result.summary.theory==='pa'&&result.summary.arithmetic);const saved=saveResult(result,join(out,id));console.log(id+' verified '+saved.zeroAxiomDeclarations.length)}}finally{await worker.close()}