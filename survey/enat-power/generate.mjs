import '../../tools/proofs.mjs'
import {vars,s,add,mul,eq,le,lt,neg,imp,and,lemma,apply,use,request,both,intro,mp,left,right,sym,congr,have,via,cases} from '../../tools/calculus.mjs'
import {iff,pos} from '../../tools/divisibility.mjs'
import {fromEq,refl,eqLE,unsucc,succLe,posSucc,ne,zero,strict,conflict,change} from '../../tools/order.mjs'
import {sub} from '../../tools/graphs.mjs'
import {subZero} from '../../tools/truncated.mjs'
import {arithmeticFor} from '../../tools/natural.mjs'
import {prover,saveResult} from '../../tools/prover.mjs'
import {mkdirSync,readFileSync,writeFileSync,existsSync} from 'node:fs'
import {join,dirname} from 'node:path'
import {fileURLToPath} from 'node:url'
import assert from 'node:assert/strict'
const [a,b,z,t,n]=vars('a b z t n')
const rows=[]
function L(id,xs,hs,g,d){lemma(id,xs,hs,g,d);rows.push(id)}
const not1=a=>neg(eq(a,1)), nz=a=>neg(eq(a,0)), finite=a=>lt(0,a)
const zeroNe1=ne(0,1,posSucc(0)),zeroNe2=ne(0,2,posSucc(1))
L('enat_mul_top_cases',[a,z],[imp(eq(a,1),eq(z,1)),imp(not1(a),eq(z,0))],
  and(iff(eq(z,0),not1(a)),iff(eq(z,1),eq(a,1))),
  both(both(intro(intro(mp(eq(0,1),zeroNe1,via(z,sym(),mp(eq(a,1),'hyp','hyp'))))),
    intro(mp(not1(a),'hyp','hyp'))),
    both(intro(['dne',intro(mp(eq(0,1),zeroNe1,via(z,sym(mp(not1(a),'hyp','hyp')),'hyp')))]),
    intro(mp(eq(a,1),'hyp','hyp')))))
L('enat_npow_status',[a,n,z],[imp(and(eq(a,0),nz(n)),eq(z,0)),imp(nz(a),nz(z)),imp(eq(n,0),eq(z,2))],
  and(iff(eq(z,0),and(eq(a,0),nz(n))),imp(eq(n,0),eq(z,2))),
  both(both(intro(both(['dne',intro(mp(eq(z,0),mp(nz(a),'hyp','hyp'),'hyp'))],
    intro(mp(eq(0,2),zeroNe2,via(z,sym(),mp(eq(n,0),'hyp','hyp')))))),
  intro(mp(and(eq(a,0),nz(n)),'hyp','hyp'))),'hyp'))
L('enat_cast_mul',[a,b],[],eq(s(mul(a,b)),s(mul(a,b))),'rfl')
L('enat_mul_payload',[a,b],[],and(eq(mul(a,b),mul(a,b)),and(eq(mul(a,0),0),eq(mul(0,b),0))),
  both('rfl',both(use('mul_zero',a),use('zero_mul',b))))
L('enat_tonat_sub_zero',[b,z],[sub(0,b,z)],eq(z,0),subZero(0,b,z,zero(b)))
L('enat_tonat_add',[a,b],[],eq(add(a,b),add(a,b)),'rfl')
L('enat_tonat_sub',[a],[],eq(a,a),'rfl')
L('enat_code_reflexive',[a],[],eq(a,a),'rfl')
L('enat_succ_order',[a,b],[],and(iff(le(s(a),b),lt(a,b)),iff(lt(a,s(b)),le(a,b))),
  both(both(intro('hyp'),intro('hyp')),both(intro(unsucc(a,b,'hyp')),intro(succLe(a,b,'hyp')))))
L('enat_one_le',[a],[],iff(le(1,a),nz(a)),
  both(intro(intro(mp(eq(0,a),ne(0,a,'hyp'),sym()))),intro(pos(a))))
L('enat_lt_one',[a],[],iff(lt(a,1),eq(a,0)),
  both(intro(eqLE(a,0,unsucc(a,0,'hyp'),zero(a))),intro(fromEq(s(a),1,congr(t,s(t),a,0)))))
L('enat_lt_two',[a],[],iff(lt(a,2),le(a,1)),both(intro(unsucc(a,1,'hyp')),intro(succLe(a,1,'hyp'))))
L('enat_gt_one',[a],[lt(1,a)],and(nz(a),not1(a)),
  both(intro(conflict(1,0,change(t=>lt(1,t),a,0,'hyp','hyp'),zero(1))),
    intro(mp(lt(1,1),use('lt_irrefl',1),change(t=>lt(1,t),a,1,'hyp','hyp')))))
L('enat_le_one',[a],[],iff(le(a,1),neg(and(nz(a),not1(a)))),
  both(intro(intro(mp(eq(a,1),right(nz(a)),eqLE(a,1,'hyp',pos(a,left(not1(a))))))),
    intro(cases(le(a,1),eq(a,0),change(t=>le(t,1),0,a,sym(),zero(1)),
      change(t=>le(t,1),1,a,sym(['dne',intro(mp(and(nz(a),not1(a)),'hyp',both('hyp','hyp')))]),refl(1))))))

const root=dirname(fileURLToPath(import.meta.url)),out=join(root,'receipts');mkdirSync(out,{recursive:true})
const selected=process.argv.slice(2),active=rows.filter(id=>!selected.length||selected.includes(id))
for(const id of active){const draft=request(id),task=[draft[0],draft[1],'?'],pin=join(root,'pins',id+'.json');mkdirSync(dirname(pin),{recursive:true});if(!existsSync(pin))writeFileSync(pin,JSON.stringify(task)+'\n',{flag:'wx'});else assert.deepEqual(JSON.parse(readFileSync(pin,'utf8')),task,'Immutable '+id);assert.ok(arithmeticFor(task[1]),id+' no arithmetic sidecar')}
const worker=prover([])
try{for(const id of active){if(existsSync(join(out,id,'evidence.json'))){console.log(id+' already verified');continue}const draft=request(id),task=JSON.parse(readFileSync(join(root,'pins',id+'.json'),'utf8')),result=await worker.verify(task,draft);if(!result.ok){console.error(id,JSON.stringify(result.trial));continue}assert.ok(result.kernel&&result.summary.standalone&&result.summary.theory==='pa'&&result.summary.arithmetic);const saved=saveResult(result,join(out,id));console.log(id+' verified '+saved.zeroAxiomDeclarations.length)}}finally{await worker.close()}

