import assert from 'node:assert/strict'
import {mkdtempSync,mkdirSync,readFileSync,readdirSync,writeFileSync,unlinkSync,rmdirSync} from 'node:fs'
import {join} from 'node:path'
import {arithmeticFor,arithmeticSource,generalArithmetic} from '../tools/natural.mjs'
import {entries} from '../tools/proofs.mjs'
import {expectedLog} from '../tools/records.mjs'
import {here,json,run,sha,line} from '../tools/environment.mjs'
import {client} from '../tools/client.mjs'

const x=['v',0],y=['v',1]
const eq=(a,b)=>['=',a,b],all=p=>['all',p],ex=p=>['ex',p]
const fixed=eq(x,x)
const bounded=ex(['and',['le',x,3],fixed])
for(const f of [fixed,ex(fixed),ex(eq(['s',x],x)),['allS','bot'],['exS','bot'],
    ex(['and',['lt',x,x],fixed]),ex(['and',['lt',x,1],all(fixed)]),
    eq(['v',-1],3),eq(0,256),['and',fixed],['le',0,'by rfl'],['rfl']])
  assert.equal(arithmeticFor(f),null,JSON.stringify(f))
assert.throws(()=>arithmeticFor(eq(0,0),'Replay\n#check Nat'))
assert.ok(arithmeticFor(bounded).bounded)
assert.ok(arithmeticFor(all(['imp',['le',x,0],bounded])).bounded)
assert.ok(!arithmeticFor(all(['imp',['le',x,x],bounded])).bounded)
for(const f of [ex(eq(['*',x,0],0)),all(ex(eq(y,['+',x,0]))),all(ex(eq(['*',x,1],y))),
    all(['iff',['le',x,x],['not','bot']]),['within',2,4,2],eq(['pair',0,1],1)])
  assert.ok(arithmeticFor(f),JSON.stringify(f))
const eligible=[...entries.values()].filter(r=>arithmeticFor(r.formula))
assert.ok(eligible.length>=331)
const api=client()
try{
  const task=json('examples/bounded.task.json'),draft=json('examples/bounded.draft.json')
  const output=await api.verify(task,draft)
  assert.ok(output.ok&&output.kernel&&output.summary.standalone)
  assert.equal(output.summary.sha256.task,sha(line(task)))
  const side=arithmeticSource(task)
  assert.deepEqual(output.summary.arithmetic,side.report)
  assert.equal(output.arithmeticSource,side.src)
  assert.match(side.report.statement,/∀ n0.*∃ n1.*≤ n0.*∀ n2.*<.*n1.*≤ n0/)
  assert.deepEqual(side.report.premises,[])
  assert.ok(side.report.zeroAxiomDeclarations.includes('Peanlib.Arithmetic.Sentence.fromPA'))
  assert.ok(side.report.zeroAxiomDeclarations.includes('Replay.arithmeticEquivalent'))
  const symmetric=await api.verify(['pa',ex(fixed),'?'],['pa',ex(fixed),['witness',0,'rfl']])
  assert.ok(symmetric.ok&&symmetric.kernel&&symmetric.summary.standalone)
  assert.equal(symmetric.summary.arithmetic,null)
  assert.equal(symmetric.arithmeticSource,undefined)
  assert.match(symmetric.src,/theorem paProof/)
  for(const [f,t] of [[eq(['*',x,0],0),7],[eq(3,['+',x,1]),2]]){
    const out=await api.verify(['pa',ex(f),'?'],['pa',ex(f),['witness',t,'ring']])
    assert.ok(out.ok&&out.summary.arithmetic)
    assert.match(out.summary.arithmetic.statement,/∃ n0/)
  }
}finally{await api.close()}

// Exercise the module's public arithmetic theorems from a separate file.
const work=here('.work')
mkdirSync(work,{recursive:true})
const base=mkdtempSync(join(work,'test-arithmetic-')),dir=join(base,'ProofKit')
const files=['task.json','proof.json','evidence.json','Replay.lean','Peanlib.olean',
  'lean-toolchain','Peanlib.lean','module.json','Check.lean','Use.lean']
try{
  const report=JSON.parse(run(process.execPath,['peanlib.mjs','module',dir,
    '--linear','examples/linear.task.json','nat_even_add','quotient_unique']))
  assert.equal(report.components.length,3)
  assert.ok(report.kernel&&report.importChecked&&report.standalone)
  assert.ok(generalArithmetic.every(n=>report.general.includes(n)))
  const theorem=report.components[2]
  assert.equal(theorem.task,sha(line(json('examples/linear.task.json'))))
  assert.deepEqual(theorem.arithmetic.premises,[])
  assert.equal(theorem.namespace,'Peanlib.Checked.submission')
  assert.ok(theorem.declarations.includes(theorem.namespace+'.arithmeticEncoding'))
  assert.ok(report.components[0].arithmetic.statement.includes('∃'))
  assert.ok(report.components[1].arithmetic)
  const use=readFileSync(here('examples/Arithmetic.lean'),'utf8')
  writeFileSync(join(dir,'Use.lean'),use,{flag:'wx'})
  assert.equal(run('lean',['Use.lean'],{cwd:dir,env:{...process.env,LEAN_PATH:dir,LEAN_SRC_PATH:''}}),
    expectedLog(['treeBound','certifiedTreeBound']))
  assert.deepEqual(readdirSync(dir).sort(),files.sort())
}finally{
  for(const file of files){
    try{unlinkSync(join(dir,file))}catch(e){if(e.code!=='ENOENT')throw e}
  }
  try{rmdirSync(dir)}catch(e){if(e.code!=='ENOENT')throw e}
  rmdirSync(base)
}
console.log('Checked arithmetic interpretation, witness bounds, task identity and separate import.',
  eligible.length,'library statements have eligible syntax.')
