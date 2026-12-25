// Four immutable scope-review targets: exact Mathlib div2 definitions fold
// into the existing quotient graph. No source theorem is used to prove them.
import '../tools/proofs.mjs'
import {vars,lemma,apply,both,eq,use,request} from '../tools/calculus.mjs'
import {quotient as Q} from '../tools/graphs.mjs'
import {translation} from './translate.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {mkdirSync,writeFileSync} from 'node:fs'
import {join,resolve} from 'node:path'
import assert from 'node:assert/strict'
const [n,q,p]=vars('number quotient other'),num=x=>['num',String(x)],div=x=>['div',x,num(2)],v=['v',0]
lemma('scope_div2_val',[n,q,p],[Q(n,2,q),Q(n,2,p)],eq(q,p),apply('quotient_unique',[n,2,q,p]))
const rows=[['scope_div2_val',['all',['=',div(v),div(v)]]]]
for(const [id,a,b,r] of [['scope_div2_zero',0,0,0],['scope_div2_one',1,0,1],['scope_div2_two',2,1,0]]){
  lemma(id,[q],[Q(a,2,q)],eq(q,b),apply('quotient_unique',[a,2,q,b],['hyp',apply('division_quotient',[a,2,b,r],[both(r===0?use('rp_pos_succ',1):use('le_refl',2),'ring')])]))
  rows.push([id,['=',div(num(a)),num(b)]])
}
assert.equal(process.argv.length,3,'Usage: node survey/scope-div2.mjs NEW_DIRECTORY')
const out=resolve(process.argv[2]);mkdirSync(out)
const worker=prover([]),results=[]
try{for(const [id,ast] of rows){
  const d=request(id),t=translation(ast).task
  assert.deepEqual(d.slice(0,2),t.slice(0,2),id+' does not match pinned arithmetic target')
  const result=await worker.verify(t,d)
  assert.ok(result.ok&&result.kernel&&result.summary.standalone&&result.summary.theory==='pa',id)
  const saved=saveResult(result,join(out,id));results.push({id,...saved})
  console.log(id+' PA certificate, kernel and standalone replay verified; '+saved.zeroAxiomDeclarations.length+' zero-axiom declarations')
}}finally{await worker.close()}
writeFileSync(join(out,'summary.json'),JSON.stringify(results,null,2)+'\n',{flag:'wx'})