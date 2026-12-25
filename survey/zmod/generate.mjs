import '../../tools/proofs.mjs'
import {vars,s,add,mul,eq,le,lt,neg,imp,and,ex,lemma,apply,use,request,both,intro,mp,left,right,via,sym,congr,obtain,witness,have,cases} from '../../tools/calculus.mjs'
import {refl,zero,ltLe,weaken,ne} from '../../tools/order.mjs'
import {remainder as R} from '../../tools/graphs.mjs'
import {arithmeticFor} from '../../tools/natural.mjs'
import {prover,saveResult} from '../../tools/prover.mjs'
import {mkdirSync,readFileSync,writeFileSync,existsSync} from 'node:fs'
import {join,dirname} from 'node:path'
import {fileURLToPath} from 'node:url'
import assert from 'node:assert/strict'
const [a,m,r,x,y]=vars('a modulus residue x y')
const rows=['remainder_unique','remainder_zero','remainder_le','remainder_eq_zero_iff_dvd','remainder_zero_divisor']
function L(id,xs,hs,goal,proof){lemma(id,xs,hs,goal,proof);rows.push(id)}
const bound=(a,m,r,h='hyp',p='hyp')=>left(ex(y,eq(add(mul(m,y),r),a)),mp(lt(0,m),right(imp(eq(m,0),eq(r,a)),p),h))
L('zmod_rem_bound',[a,m,r],[R(a,m,r),lt(0,m)],lt(r,m),bound(a,m,r))
const small=(a,m)=>both(intro('rfl'),intro(both('hyp',witness(0))))
L('zmod_rem_small',[a,m,r],[R(a,m,r),lt(a,m)],eq(r,a),apply('remainder_unique',[a,m,r,a],['hyp',small(a,m)]))
L('zmod_rem_idem',[a,m,r,x],[R(a,m,r),R(r,m,x)],eq(x,r),cases(eq(x,r),eq(m,0),
  (await import('../../tools/division.mjs')).rzero(r,m,x,'hyp','hyp'),
  apply('zmod_rem_small',[r,m,x],['hyp',bound(a,m,r,(await import('../../tools/divisibility.mjs')).pos(m))])))
L('zmod_bound_le',[a,m],[lt(a,m)],le(a,m),weaken(a,m))
const root=dirname(fileURLToPath(import.meta.url)),out=join(root,'receipts');mkdirSync(out,{recursive:true})
const selected=process.argv.slice(2),active=rows.filter(id=>!selected.length||selected.includes(id))
for(const id of active){const draft=request(id),task=[draft[0],draft[1],'?'],pin=join(root,'pins',id+'.json');mkdirSync(dirname(pin),{recursive:true});if(!existsSync(pin))writeFileSync(pin,JSON.stringify(task)+'\n',{flag:'wx'});else assert.deepEqual(JSON.parse(readFileSync(pin,'utf8')),task,'Immutable '+id);assert.ok(arithmeticFor(task[1]),id+' no arithmetic sidecar')}
const worker=prover([])
try{for(const id of active){if(existsSync(join(out,id,'evidence.json'))){console.log(id+' already verified');continue}const draft=request(id),task=JSON.parse(readFileSync(join(root,'pins',id+'.json'),'utf8')),result=await worker.verify(task,draft);if(!result.ok){console.error(id,JSON.stringify(result.trial));continue}assert.ok(result.kernel&&result.summary.standalone&&result.summary.theory==='pa'&&result.summary.arithmetic);const saved=saveResult(result,join(out,id));console.log(id+' verified '+saved.zeroAxiomDeclarations.length)}}finally{await worker.close()}