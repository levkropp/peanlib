import assert from 'node:assert/strict'
import vm from 'node:vm'
import {here,git,save,run,sha,pretty} from '../../tools/environment.mjs'
import {checkout,environment} from '../../survey/workspace.mjs'
import {leanPin} from '../../tools/records.mjs'
import {codeForTypes} from '../../survey/type-dependencies.mjs'
const main=process.env.PEANLIB_SOURCE_ROOT??here(),commit='362077116cce0752d5eaaf81d8a114f7af1c2695'
const header=vm.runInNewContext(git(main,'show',commit+':docs/header.js'))
const ledger=JSON.parse(git(main,'show',commit+':sources/scope-evidence.json'))
const bySource=new Map(ledger.entries.map(r=>[r.source,r]))
const rows=header.supplemental.exact
assert.equal(rows.length,286);assert.equal(header.summary.supplementalExact,286)
assert.equal(new Set(rows.map(r=>r.name)).size,286)
for(const r of rows)assert.ok(bySource.has(r.name),r.name)
const all=new Map(rows.map(r=>[r.name,{name:r.name,path:r.path}]))
const code=codeForTypes(all),path='.work/PublishedSupplementalTypeAudit.lean'
save(path,code)
leanPin()
const root=checkout(),env=environment(root,false)
console.log('Pinned Mathlib source audit',commit,header.summary.revision,'of',rows.length,'source theorem types; modules',new Set(rows.map(r=>r.path)).size)
const log=run('lean',[path],{env})
save('.work/PublishedSupplementalTypeAudit.log',log)
const records=log.trimEnd().split('\n').map(JSON.parse)
assert.equal(records.length,rows.length)
const result=records.map(([name,actual],i)=>{
 const r=rows[i],entry=bySource.get(name)
 assert.equal(name,r.name);assert.ok(actual.every(s=>typeof s==='string'));assert.equal(new Set(actual).size,actual.length)
 actual.sort()
 const declared=entry.mathlibTypeAxioms??[],exactDeclared=entry.paCertificate.exact_import.source_type_axioms??[]
 return {source:name,path:r.path,theorem:r.exact.theorem,comparisonPath:r.exact.comparison_path,freshPath:r.exact.fresh_import_path,normalized:entry.normalized===true,actualSourceTypeAxioms:actual,declaredSourceTypeAxioms:[...declared].sort(),exactDeclared:[...exactDeclared].sort(),mismatch:JSON.stringify(actual)!==JSON.stringify([...declared].sort())||JSON.stringify(actual)!==JSON.stringify([...exactDeclared].sort()),unreported:actual.length>0&&!entry.normalized}
})
const affected=result.filter(r=>r.mismatch||r.unreported)
const report={commit,mathlibRevision:header.summary.revision,codeSha256:sha(code),count:result.length,affected,records:result,statistics:{withSourceDependencies:result.filter(r=>r.actualSourceTypeAxioms.length).length,declaredNormalized:result.filter(r=>r.normalized).length,mismatches:affected.length}}
save('.work/PublishedSupplementalTypeAudit.json',pretty(report))
console.log(JSON.stringify(report.statistics))
for(const r of affected)console.log('AFFECTED',r.source,JSON.stringify(r.actualSourceTypeAxioms),'normalized',r.normalized,'declared',JSON.stringify(r.declaredSourceTypeAxioms),r.path)
