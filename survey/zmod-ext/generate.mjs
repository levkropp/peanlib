import '../../tools/proofs.mjs'
import {vars,s,add,mul,eq,le,lt,neg,imp,and,ex,lemma,apply,use,request,both,intro,mp,left,right,via,sym,congr,obtain,witness,have,cases,absurd} from '../../tools/calculus.mjs'
import {refl,zero,ltLe,weaken,ne,posSucc,trans,plusLt,cancelLt,change,notLe,notLt,opposite,fromEq,eqLE,leLt,convert} from '../../tools/order.mjs'
import {remainder as R,sub as S} from '../../tools/graphs.mjs'
import {remWitness} from '../../tools/division.mjs'
import {subEq,subZero} from '../../tools/truncated.mjs'
import {pos,iff,addCan,forward,reverse} from '../../tools/divisibility.mjs'
import {arithmeticFor} from '../../tools/natural.mjs'
import {prover,saveResult} from '../../tools/prover.mjs'
import {mkdirSync,readFileSync,writeFileSync,existsSync} from 'node:fs'
import {join,dirname} from 'node:path'
import {fileURLToPath} from 'node:url'
import assert from 'node:assert/strict'
const [a,b,m,t,r,d,x,q,u]=vars('a b modulus diff residue target tmp q rewrite')
const rows=['remainder_unique','remainder_zero_divisor','remainder_le']
function L(id,xs,hs,goal,proof){lemma(id,xs,hs,goal,proof);rows.push(id)}
const bound=(a,m,r,h='hyp',p='hyp')=>left(ex(q,eq(add(mul(m,q),r),a)),remWitness(a,m,r,h,p))
const small=(a,m)=>both(intro('rfl'),intro(both('hyp',witness(0))))
L('zmod_ext_rem_small',[a,m,r],[R(a,m,r),lt(a,m)],eq(r,a),apply('remainder_unique',[a,m,r,a],['hyp',small(a,m)]))
L('zmod_ext_rem_eq_iff_lt',[a,m,r],[R(a,m,r),lt(0,m)],iff(eq(r,a),lt(a,m)),both(intro(change(u=>lt(u,m),r,a,'hyp',bound(a,m,r))),intro(apply('zmod_ext_rem_small',[a,m,r]))))
const impossible=intro(absurd(mp(eq(0,m),ne(0,m,leLt(0,a,m,zero(a),'hyp')),sym())))
const absdiff=subEq(m,a,t,weaken(a,m))
const dSmall=(m,a,t,e)=>cancelLt(t,m,a,change(u=>lt(u,add(m,a)),m,add(t,a),via(add(a,t),sym(absdiff),'ring'),change(u=>lt(m,u),add(a,m),add(m,a),'ring',change(u=>lt(u,add(a,m)),add(0,m),m,'ring',plusLt(0,a,m,m,pos(a),refl(m))))))
L('zmod_ext_neg',[m,a,t,r],[lt(a,m),S(m,a,t),R(t,m,r)],and(imp(eq(a,0),eq(r,0)),imp(neg(eq(a,0)),eq(r,t))),both(
 intro(have(eq(t,m),via(add(0,t),'ring',add(a,t),congr(u,add(u,t),0,a,sym()),absdiff),apply('remainder_unique',[t,m,r,0],['hyp',both(impossible,intro(both('hyp',witness(1,via(m,'ring',sym())))))]))),
 intro(apply('zmod_ext_rem_small',[t,m,r],['hyp',dSmall(m,a,t)]))))
const sum=add(a,b),sumDiff=subEq(sum,m,d),below=plusLt(a,m,b,m,'hyp',weaken(b,m))
const single=cancelLt(d,m,m,change(u=>lt(u,add(m,m)),sum,add(d,m),via(add(m,d),sym(sumDiff),'ring'),below))
L('zmod_ext_carry',[m,a,b,d,r],[lt(a,m),lt(b,m),le(m,sum),S(sum,m,d),R(sum,m,r)],eq(r,d),
 apply('remainder_unique',[sum,m,r,d],['hyp',both(impossible,intro(both(single,witness(1,via(add(m,d),'ring',sumDiff)))))]))
const abDiff=subEq(a,b,d),ntDiff=subEq(m,b,t,weaken(b,m))
const dLe=apply('sub_le',[a,b,d])
const dBelow=leLt(d,a,m,dLe,'hyp')
const split=addCan(add(m,d),add(t,a),b,via(add(add(b,d),m),'ring',add(a,m),congr(u,add(u,m),add(b,d),a,abDiff),add(a,add(b,t)),congr(u,add(a,u),m,add(b,t),sym(ntDiff)),'ring'))
L('zmod_ext_sub',[m,a,b,t,d,r],[lt(a,m),lt(b,m),le(b,a),S(m,b,t),S(a,b,d),R(add(t,a),m,r)],eq(r,d),
 apply('remainder_unique',[add(t,a),m,r,d],['hyp',both(impossible,intro(both(dBelow,witness(1,via(add(m,d),'ring',split)))))]))
const root=dirname(fileURLToPath(import.meta.url)),out=join(root,'receipts');mkdirSync(out,{recursive:true})
const selected=process.argv.slice(2),active=rows.filter(id=>!selected.length||selected.includes(id))
for(const id of active){const draft=request(id),task=[draft[0],draft[1],'?'],pin=join(root,'pins',id+'.json');mkdirSync(dirname(pin),{recursive:true});if(!existsSync(pin))writeFileSync(pin,JSON.stringify(task)+'\n',{flag:'wx'});else assert.deepEqual(JSON.parse(readFileSync(pin,'utf8')),task,'Immutable '+id);assert.ok(arithmeticFor(task[1]),id+' no arithmetic sidecar')}
const worker=prover([])
try{for(const id of active){if(existsSync(join(out,id,'evidence.json'))){console.log(id+' already verified');continue}const draft=request(id),task=JSON.parse(readFileSync(join(root,'pins',id+'.json'),'utf8')),result=await worker.verify(task,draft);if(!result.ok){console.error(id,JSON.stringify(result.trial.issues?.map(i=>({path:i.path,reason:i.reason,goal:i.goal,claim:i.claim}))));continue}assert.ok(result.kernel&&result.summary.standalone&&result.summary.theory==='pa'&&result.summary.arithmetic);const saved=saveResult(result,join(out,id));console.log(id+' verified '+saved.zeroAxiomDeclarations.length)}}finally{await worker.close()}