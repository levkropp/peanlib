import assert from 'node:assert/strict'
import {resolve,delimiter} from 'node:path'
import {fileURLToPath} from 'node:url'
import {here,save,sha,pretty,read,run,pin} from '../tools/environment.mjs'
import {leanPin} from '../tools/records.mjs'
import {revision} from './catalog.mjs'
import {checkout,environment} from './workspace.mjs'
import {targets,mappings,checkTargets} from './targets.mjs'
import {bridge,pureModule,mathlibModule,auxiliaryProofs} from './bridges.mjs'

export function prepare(all=targets()){
  checkTargets(all)
  const rows=[...mappings(all)].map(([name,id])=>bridge(all.get(name),id))
  const support=auxiliaryProofs(rows)
  const pure=pureModule([...support,...rows]),exact=mathlibModule(rows,'PeanlibPure')
  const evidence={lean:'4.33.1',peanis:pin,mathlib:revision,source:sha(pure),comparison:sha(exact),
    support:support.map(({id,task,replay})=>({id,task,replay})),
    declarations:rows.map(({id,name,task,replay,statement,code,needs})=>({
      name,id,task,replay,statement,...(needs.length?{needs}:{}),bridge:sha(code),from:'exportedNegative',
      premises:[],axioms:[]}))}
  return {rows,pure,exact,evidence,support}
}

export function checkComparisons(all){
  const {evidence}=prepare(all)
  assert.ok(read('sources/comparisons.json')===pretty(evidence),'Stale Lean comparison record')
  return evidence.declarations
}
if(process.argv[1]&&resolve(process.argv[1])===fileURLToPath(import.meta.url)){
  const flags=process.argv.slice(2)
  assert.ok(flags.every(f=>['--pure','--write','--lean-path','--generate'].includes(f)))
  const pureOnly=flags.includes('--pure'),write=flags.includes('--write'),generate=flags.includes('--generate')
  assert.ok(!write||(!pureOnly&&!generate),'A full successful signature check is required to record comparisons')
  const {pure,exact,evidence,rows,support}=prepare()
  const stage='.work/comparison/',name=stage+'PeanlibPure',test=stage+'AsMathlib.lean'
  save(name+'.lean',pure)
  save(test,exact)
  if(generate){
    console.log('Generated comparison sources under '+stage+' without running Lean.')
  }else{
    leanPin()
    const log=run('lean',['--root='+stage,'-o',name+'.olean',name+'.lean'],
      {env:{...process.env,LEAN_PATH:'',LEAN_SRC_PATH:''},timeout:7200000})
    save(stage+'pure.log',log)
    assert.doesNotMatch(log,/depends on axioms:|uses .*sorry|error:/)
    assert.equal(log.match(/does not depend on any axioms/g)?.length,6*(rows.length+support.length))
    console.log('Stock Lean checked',rows.length,'arithmetic equivalences and their PA proofs with zero axioms.')
    if(support.length)console.log('Replayed supporting PA theorems',support.map(x=>x.id).join(', '))
    if(!pureOnly){
      const env=environment(checkout(),flags.includes('--lean-path'))
      env.LEAN_PATH=here(stage)+delimiter+env.LEAN_PATH
      const audit=run('lean',[test],{env})
      save(stage+'exact.log',audit)
      assert.equal(audit.trim(),'Kernel checked '+rows.length+' original Mathlib signatures with zero axioms.')
      console.log(audit.trim())
      if(write)save('sources/comparisons.json',pretty(evidence))
    }
    assert.ok(read('sources/comparisons.json')===pretty(evidence),'Stale comparison record')
  }
}
