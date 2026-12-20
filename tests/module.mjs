import assert from 'node:assert/strict'
import {mkdirSync,mkdtempSync,readFileSync,readdirSync,rmdirSync,unlinkSync} from 'node:fs'
import {delimiter,join} from 'node:path'
import {here,peanis,run,sha,read} from '../tools/environment.mjs'
import {expectedLog,paths} from '../tools/records.mjs'
import {mergePreludes} from '../tools/module.mjs'

assert.throws(()=>mergePreludes([{prelude:'first'},{prelude:'second'}]))
const folder=here('.work')
mkdirSync(folder,{recursive:true})
for(const linked of [false,true]){
  const base=mkdtempSync(join(folder,'imports-')),dir=join(base,'ProofKit')
  const env={...process.env,LEAN_PATH:linked?[dir,join(peanis,'.lake','build','lib','lean')].join(delimiter):dir,
    LEAN_SRC_PATH:''}
  const cli=['peanlib.mjs','module',dir,'Nat.even_add','nat_dist_comm']
  if(linked)cli.push('--peanis','--draft','examples/twice.task.json','examples/twice.draft.json')
  const input=name=>readFileSync(join(dir,name),'utf8')
  const files=['Peanlib.lean','Check.lean','Peanlib.olean','lean-toolchain','module.json']
  if(linked)files.push('task.json','proof.json','Replay.lean','evidence.json')
  try{
    const report=JSON.parse(run(process.execPath,cli))
    assert.ok(report.ok&&report.importChecked&&report.kernel&&report.theory==='pa')
    assert.equal(report.standalone,!linked)
    assert.equal(report.components.length,linked?3:2)
    assert.equal(report.components[0].task,sha(read(paths('nat_even_add').task)))
    assert.equal(report.components[1].mathlibName,'Nat.dist_comm')
    assert.deepEqual(report.components[1].originalPremises,[])
    assert.ok(report.general.includes('Peanlib.accepted_iff'))
    assert.ok(report.general.includes('Peanlib.noAcceptedFalse'))
    assert.deepEqual(report.axioms,[])
    assert.equal(sha(input('Peanlib.lean')),report.sha256.source)
    assert.equal(sha(input('Check.lean')),report.sha256.check)
    assert.equal(/^import Peanis$/m.test(input('Peanlib.lean')),linked)
    assert.doesNotMatch(input('Peanlib.lean'),/^import Mathlib/m)
    if(linked){
      assert.equal(input('task.json'),read('examples/twice.task.json'))
      assert.equal(report.components[2].replay,sha(input('Replay.lean')))
      assert.equal(report.components[2].namespace,'Peanlib.Checked.submission')
    }
    assert.deepEqual(readdirSync(dir).sort(),files.sort())
    assert.equal(run('lean',['examples/Use.lean'],{env}),expectedLog(['doubleEven','evenAddChecked']))
    // Refuse a pre-existing directory, even if it already holds a complete module.
    run(process.execPath,['peanlib.mjs','module',dir,'distance_total'],{status:2})
    assert.equal(sha(input('Peanlib.lean')),report.sha256.source)
  }finally{
    for(const name of files){
      try{unlinkSync(join(dir,name))}catch(e){if(e.code!=='ENOENT')throw e}
    }
    try{rmdirSync(dir)}catch(e){if(e.code!=='ENOENT')throw e}
    rmdirSync(base)
  }
}
console.log('Standalone and linked imports, PA guarantees, exact comparisons and custom draft passed.')
