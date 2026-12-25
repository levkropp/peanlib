import assert from 'node:assert/strict'
import {availableParallelism} from 'node:os'
import {resolve,delimiter} from 'node:path'
import {fileURLToPath} from 'node:url'
import {here,save,sha,pretty,read,run,pin} from '../tools/environment.mjs'
import {leanPin} from '../tools/records.mjs'
import {partition,savePlan,checkPlan} from './batch.mjs'
import {revision} from './catalog.mjs'
import {checkout,environment} from './workspace.mjs'
import {targets,mappings,checkTargets} from './targets.mjs'
import {bridge,pureModule,mathlibModule,auxiliaryProofs,importAudit,adapter} from './bridges.mjs'
import {typeDependencies} from './type-dependencies.mjs'

export function prepare(all=targets(),selection=[]){
  checkTargets(all)
  const ports=mappings(all)
  const byId=new Map([...ports].map(([name,id])=>[id,name]))
  const requested=selection.map(n=>ports.has(n)?n:byId.get(n))
  assert.ok(requested.every(Boolean),'Choose mapped Mathlib names or Peanlib IDs')
  const wanted=new Set(requested)
  assert.equal(wanted.size,selection.length,'Duplicate theorem selection')
  const rows=[...ports].filter(([name])=>!wanted.size||wanted.has(name))
    .map(([name,id])=>bridge(all.get(name),id))
  const support=auxiliaryProofs(rows)
  const pure=pureModule([...support,...rows]),exact=mathlibModule(rows,'PeanlibPure')
  const deps=typeDependencies(all)
  const recheck=importAudit(rows,deps)
  const plan=partition(pure,rows,support)
  const evidence={lean:'4.33.1',peanis:pin,mathlib:revision,source:sha(pure),comparison:sha(exact),
    modules:plan.modules,recheck:sha(recheck),
    support:support.map(({id,task,replay})=>({id,task,replay})),
    declarations:rows.map(row=>{
      const {id,name,task,replay,statement,code,needs,normalized}=row
      const typeAxioms=deps.get(name)
      if(!normalized)assert.deepEqual(typeAxioms,[],'A clean comparison type is required for '+name)
      return {name,id,task,replay,statement,...(needs.length?{needs}:{}),bridge:sha(code),from:'exportedNegative',
        premises:[],axioms:[],exactName:'Peanlib.AsMathlib.'+id,normalized,
        ...(normalized?{exactView:adapter(row).type,typeAxioms}:{})}
    })}
  return {rows,pure,exact,recheck,evidence,support,plan}
}

export function checkComparisons(all){
  const {evidence}=prepare(all)
  assert.ok(read('sources/comparisons.json')===pretty(evidence),'Stale Lean comparison record')
  return evidence.declarations
}
if(process.argv[1]&&resolve(process.argv[1])===fileURLToPath(import.meta.url)){
  const flags=[],only=[]
  for(let i=2;i<process.argv.length;i++){
    const arg=process.argv[i]
    if(arg==='--only'){
      const name=process.argv[++i]
      assert.ok(name&&!name.startsWith('-'),'--only needs a mapped name or ID')
      only.push(name)
    }else{
      assert.ok(['--pure','--write','--lean-path','--generate'].includes(arg),'Unknown option '+arg)
      flags.push(arg)
    }
  }
  const pureOnly=flags.includes('--pure'),write=flags.includes('--write'),generate=flags.includes('--generate')
  assert.ok(!write||(!pureOnly&&!generate&&!only.length),'A full successful signature check is required to record comparisons')
  const {pure,exact,recheck,evidence,rows,support,plan}=prepare(targets(),only)
  const stage='.work/comparison/'+(only.length?'selected-'+evidence.source.slice(0,16)+'/':'')
  const test=stage+'AsMathlib.lean'
  if(only.length)console.log('Selected',rows.map(r=>r.name).join(', '), '→',stage,'(coverage unchanged)')
  save(stage+'Combined.lean',pure)
  savePlan(stage,plan)
  save(test,exact)
  save(stage+'CheckImport.lean',recheck)
  if(generate){
    console.log('Generated comparison sources under '+stage+' without running Lean.')
  }else{
    leanPin()
    const defaultJobs=Math.max(1,Math.min(16,availableParallelism()))
    const log=await checkPlan(stage,plan,Number(process.env.PEANLIB_JOBS??defaultJobs))
    save(stage+'pure.log',log)
    assert.doesNotMatch(log,/depends on axioms:|uses .*sorry|error:/)
    assert.equal(log.match(/does not depend on any axioms/g)?.length,6*(rows.length+support.length))
    console.log('Stock Lean checked',rows.length,'arithmetic equivalences and their PA proofs with zero axioms.')
    if(support.length)console.log('Replayed supporting PA theorems',support.map(x=>x.id).join(', '))
    if(!pureOnly){
      const env=environment(checkout(),flags.includes('--lean-path'))
      env.LEAN_PATH=here(stage)+delimiter+env.LEAN_PATH
      const audit=run('lean',['--root='+stage,'-o',stage+'AsMathlib.olean',test],{env})
      save(stage+'exact.log',audit)
      assert.equal(audit.trim(),'Kernel checked '+rows.length+' original Mathlib signatures with zero axioms.')
      console.log(audit.trim())
      const imported=run('lean',[stage+'CheckImport.lean'],{env})
      save(stage+'import.log',imported)
      assert.equal(imported.trim(),'Re-imported '+rows.length+' axiom-free theorems at the exact source types.')
      console.log(imported.trim())
      if(write)save('sources/comparisons.json',pretty(evidence))
    }
    if(!only.length)assert.ok(read('sources/comparisons.json')===pretty(evidence),'Stale comparison record')
  }
}
