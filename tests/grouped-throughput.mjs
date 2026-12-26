import {readFileSync} from 'node:fs'
import {join,dirname} from 'node:path'
import {fileURLToPath} from 'node:url'
import assert from 'node:assert/strict'
import {planTypeProbe,observedProbeLog,parseObservedDeps} from '../survey/type-probe-plan.mjs'
const root=join(dirname(fileURLToPath(import.meta.url)),'..','survey','kernel-crosscheck','stock-throughput-m42','inline-evidence','fixtures')
const text=f=>readFileSync(f,'utf8').replaceAll('\r\n','\n')
const expectedLog=names=>names.map(p=>"'"+p+"' does not depend on any axioms\n").join('')
const positive=[],negative=[]
function rejects(label,fn){assert.throws(fn);negative.push(label)}
for(const cohort of ['list-vector-indexes','list-rotate-slow']){
 const old=join(root,cohort,'legacy'),fast=join(root,cohort,'inline')
 const original=text(join(old,'GroupedPort.lean')), probe=text(join(old,'TypeProbe.lean'))
 const i=probe.indexOf('run_cmd liftTermElabM do\n');assert.ok(i>0)
 const head=probe.slice(0,i),probeBlocks=probe.slice(i)
 const sources=[...probe.matchAll(/^  let source := `([^\r\n]+)$/gm)].map(m=>m[1])
 const proofs=[...original.matchAll(/^#print axioms (Peanlib\.ScopeListSum\.scopeExact_[A-Za-z0-9_]+)\s*$/gm)].map(m=>m[1])
 assert.equal(sources.length,proofs.length);assert.equal(new Set(sources).size,sources.length)
 const args={requested:true,host:original,sources,existing:new Set(),baseComparison:original,head,probeBlocks}
 const actualInline=planTypeProbe(args)
 assert.equal(actualInline.inline,true);assert.equal(actualInline.comparison,text(join(fast,'GroupedPort.lean')))
 const actualLegacy=planTypeProbe({...args,requested:false})
 assert.equal(actualLegacy.inline,false);assert.equal(actualLegacy.comparison,original);assert.equal(actualLegacy.probe,probe)
 const already=planTypeProbe({...args,existing:new Set([sources[0]])})
 assert.equal(already.inline,false);assert.equal(already.comparison,original);assert.equal(already.probe,probe)
 const unsupported=planTypeProbe({...args,host:'prelude\n'+original})
 assert.equal(unsupported.inline,false);assert.equal(unsupported.comparison,original)
 const portOld=text(join(old,'GroupedPort.log')),portFast=text(join(fast,'GroupedPort.log')),probeOld=text(join(old,'TypeProbe.log'))
 const ordinary=expectedLog(proofs)
 const legacyObserved=observedProbeLog(actualLegacy,portOld,ordinary,probeOld)
 const inlineObserved=observedProbeLog(actualInline,portFast,ordinary,undefined)
 assert.equal(inlineObserved,legacyObserved)
 const observed=parseObservedDeps(inlineObserved,proofs,expectedLog)
 const compare=parseObservedDeps(legacyObserved,proofs,expectedLog)
 assert.deepEqual(observed,compare)
 for(const mod of ['GroupedFreshRaw','GroupedFreshNormalized']){
  try{
   const lines=text(join(old,mod+'.log')).trimEnd().split('\n')
   assert.equal(lines.length%2,0)
   for(let i=0;i<lines.length;i+=2){
    const name=/^'([^']+)' does not depend on any axioms$/.exec(lines[i+1])[1]
    assert.deepEqual(JSON.parse(lines[i]),observed[proofs.indexOf(name)])
   }
   assert.equal(text(join(old,mod+'.log')),text(join(fast,mod+'.log')))
   assert.equal(text(join(old,mod+'.lean')),text(join(fast,mod+'.lean')))
  }catch(e){if(e.code!=='ENOENT')throw e}
 }
 rejects(cohort+': duplicate source',()=>planTypeProbe({...args,sources:[sources[0],sources[0]]}))
 rejects(cohort+': missing clean Port prefix',()=>observedProbeLog(actualInline,portFast.slice(1),ordinary,undefined))
 rejects(cohort+': foreign separate claim in inline path',()=>observedProbeLog(actualInline,portFast,ordinary,probeOld))
 rejects(cohort+': absent legacy probe',()=>observedProbeLog(actualLegacy,portOld,ordinary,undefined))
 rejects(cohort+': truncated classification',()=>parseObservedDeps(inlineObserved.split('\n').slice(0,-3).join('\n'),proofs,expectedLog))
 rejects(cohort+': wrong proof audit line',()=>parseObservedDeps(inlineObserved.replace(expectedLog([proofs[0]]),expectedLog(['Other.proof'])),proofs,expectedLog))
 rejects(cohort+': malformed dependency list',()=>parseObservedDeps(inlineObserved.replace(/^.*$/m,'{"bad":true}'),proofs,expectedLog))
 rejects(cohort+': duplicate raw dependency',()=>parseObservedDeps(inlineObserved.replace(/^.*$/m,'["propext","propext"]'),proofs,expectedLog))
 rejects(cohort+': duplicate saved proof',()=>parseObservedDeps(inlineObserved,[proofs[0],proofs[0]],expectedLog))
 positive.push({cohort,sources:sources.length,raw:observed.filter(a=>!a.length).length,normalized:observed.filter(a=>a.length).length,legacyBytesUnchanged:true,inlineSourceMatchesActualStockBenchmark:true,oldNewClassificationExact:true,existingSourceForcedLegacy:true,unsupportedHostForcedLegacy:true})
}
const result={positive,negative}
console.log(JSON.stringify(result))

import {validateSupplementalAppend} from '../survey/supplemental-append-audit.mjs'
const old={source:'old',value:1},next={source:'next',value:2},ledger={entries:[old]}
let calls=[]
function coverage(c,x,y,l){calls.push(l.entries.map(e=>e.source));return {exact:l.entries.map(e=>({name:e.source})),pending:[]}}
const legacy=validateSupplementalAppend({catalog:null,ledger,entries:[next],coverage})
assert.deepEqual(calls,[['old'],['old','next']])
calls=[]
const opt=validateSupplementalAppend({catalog:null,ledger,entries:[next],coverage,incremental:true})
assert.deepEqual(calls,[['old'],['next']])
assert.deepEqual(opt.combined,legacy.combined)
calls=[]
const noNew=validateSupplementalAppend({catalog:null,ledger,entries:[old],coverage,incremental:true})
assert.deepEqual(calls,[['old']]);assert.deepEqual(noNew.fresh,[])
assert.throws(()=>validateSupplementalAppend({catalog:null,ledger,entries:[{...old,value:3}],coverage,incremental:true}))
console.log('default full merged audit, optional disjoint actual validator, no-new full base, changed existing refusal passed')

assert.equal(negative.length,18);assert.equal(positive.reduce((n,r)=>n+r.sources,0),48);console.log("Stock inline probe exact archived sources/logs, 48 source identities and 18 negative checks passed.")
