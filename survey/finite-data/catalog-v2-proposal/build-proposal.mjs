// Isolated additive catalogue migration proposal. Never writes into baseline root.
import fs from 'node:fs'
import path from 'node:path'
import {pathToFileURL} from 'node:url'
import {createHash} from 'node:crypto'
import assert from 'node:assert/strict'
import {execFileSync} from 'node:child_process'
const [baselineArg,scanArg,reviewArg,generatedArg,outArg,policy='extended']=process.argv.slice(2)
assert.ok(['core','aliases','extended'].includes(policy))
for(const x of [baselineArg,scanArg,reviewArg,generatedArg,outArg])assert.ok(x,'Usage: node build-proposal.mjs BASELINE SCAN REVIEW_JSON GENERATED_JSON OUTPUT core|aliases|extended')
const baseline=path.resolve(baselineArg),out=path.resolve(outArg)
assert.ok(out!==baseline&&!out.startsWith(baseline+path.sep),'Never write into baseline checkout')
const read=f=>fs.readFileSync(f,'utf8').replaceAll('\r\n','\n')
const json=f=>JSON.parse(read(f)),sha=s=>createHash('sha256').update(s).digest('hex')
const pretty=o=>JSON.stringify(o,null,2)+'\n'
const write=(f,s)=>{const q=path.join(out,f);fs.mkdirSync(path.dirname(q),{recursive:true});fs.writeFileSync(q,s)}
const oldManifestFile=path.join(baseline,'sources/mathlib.json'),oldText=read(oldManifestFile),old=json(oldManifestFile)
const wrapper='globalThis.PeanlibIndex.add('
const code=(key,rows)=>wrapper+JSON.stringify(key)+',[\n'+rows.map(row=>JSON.stringify(row)).join(',\n')+'\n])\n'
const chunks=new Map(),fileMap=new Map(),allOldNames=new Set(),oldThms=new Set(),oldRows=new Map()
for(const [chunk,h] of Object.entries(old.chunks)){
 const text=read(path.join(baseline,'docs/catalog',chunk+'.js'));assert.equal(sha(text),h)
 const [slug,files]=JSON.parse('['+text.slice(wrapper.length,-2)+']')
 assert.equal(slug,chunk);assert.equal(code(chunk,files),text)
 chunks.set(chunk,files)
 for(const file of files){
  const [name,blob,imports,decls]=file;assert.ok(!fileMap.has(name));fileMap.set(name,file)
  oldRows.set(name,decls.map(d=>JSON.stringify(d)))
  for(const d of decls){allOldNames.add(d[0]);if(d[2]==='t')oldThms.add(d[0])}
 }
}
const review=json(reviewArg),gen=json(generatedArg),rows=[]
const category=(xs,kind)=>xs.forEach(x=>rows.push({...x,category:kind}))
category(review.direct_handwritten_exact_candidates,'handwritten')
category(review.multiline_candidates,'handwritten_multiline')
if(policy!=='core')category(review.alias_export_candidates,'explicit_alias')
if(policy==='extended')category(gen.verified_translation_attr_origin_candidates,'generated_translation')
const selected=new Map()
for(const r of rows){
 assert.ok(!allOldNames.has(r.source),'Already globally indexed '+r.source)
 assert.ok(!selected.has(r.source),'Duplicate admission '+r.source)
 assert.ok(fileMap.has(r.module.slice(8).replaceAll('.','/')),'Unknown owning Mathlib module '+r.module)
 assert.ok(Number.isSafeInteger(r.source_line)&&r.source_line>0)
 selected.set(r.source,r)
}
const scanText=read(scanArg)
assert.equal(sha(scanText),review.scan_sha256,'Compiler signature scan differs from original review')
const declarations=new Map()
for(const line of scanText.trimEnd().split('\n')){
 const [module,info]=JSON.parse(line)
 for(const [name,kind,ast,classification] of info){
  const admission=selected.get(name)
  if(!admission)continue
  assert.equal(module,admission.module);assert.equal(kind,'t')
  assert.ok(['arithmetic','nat','outside'].includes(classification));assert.equal(Boolean(ast),classification==='arithmetic')
  assert.ok(!declarations.has(name),'Repeated compiler signature '+name)
  declarations.set(name,{ast:ast??null,classification})
 }
}
assert.equal(declarations.size,selected.size)
const classificationCount={},fileDelta={},newStats={...old.stats}
for(const [name,a] of selected){
 const {ast,classification}=declarations.get(name)
 const file=a.module.slice(8).replaceAll('.','/')
 const rec=[name,a.source_line,'t',ast,classification]
 fileMap.get(file)[3].push(rec)
 const k=classification==='arithmetic'?'recognized':classification
 newStats.theorems++;newStats[k]++
 const cat=classificationCount[a.category]??={count:0,arithmetic:0,nat:0,outside:0,private:0}
 cat.count++;cat[classification]++;if(a.private)cat.private++
 const fd=fileDelta[file]??={total:0,arithmetic:0,nat:0,outside:0,byCategory:{}}
 fd.total++;fd[classification]++;fd.byCategory[a.category]=(fd.byCategory[a.category]??0)+1
 a.classification=classification
}
const compare=(a,b)=>a<b?-1:a>b?1:0
for(const file of fileMap.values()){
 const [name,,,decls]=file
 decls.sort((a,b)=>a[1]-b[1]||compare(a[0],b[0]))
 assert.deepEqual(decls.filter(d=>!selected.has(d[0])).map(d=>JSON.stringify(d)),oldRows.get(name),'Historical row mutation '+name)
}
assert.equal(newStats.theorems,old.stats.theorems+selected.size)
assert.equal(newStats.theorems,newStats.recognized+newStats.nat+newStats.outside)
const additions=[...selected.values()].sort((a,b)=>compare(a.source,b.source))
const admissionsText=pretty(additions)
const manifest={...old,catalogVersion:2,catalogPolicy:policy,previousCatalog:{version:1,manifestSha256:sha(oldText),stats:old.stats},admissionSha256:sha(admissionsText),stats:newStats,chunks:{}}
for(const [chunk,files] of chunks){
 const text=code(chunk,files)
 manifest.chunks[chunk]=sha(text)
 write('docs/catalog/'+chunk+'.js',text)
}
write('sources/mathlib.json',pretty(manifest))
write('sources/catalog-history/v1-mathlib.json',oldText)
write('sources/catalog-v2-admissions.json',admissionsText)
const comparisons=json(path.join(baseline,'sources/comparisons.json'))
const supplemental=json(path.join(baseline,'sources/scope-evidence.json'))
const canonical=new Set(comparisons.declarations.map(r=>r.name))
const supplementary=new Set(supplemental.entries.filter(r=>r.paCertificate?.exact_import).map(r=>r.source))
const exact=new Set([...canonical,...supplementary])
for(const n of exact)assert.ok(allOldNames.has(n),'Previously credited exact source not in old catalog '+n)
for(const n of exact)assert.ok(!selected.has(n),'Migration illegally credits new source '+n)
const oldDenominator=old.stats.theorems+old.stats.unresolved,newDenominator=newStats.theorems+newStats.unresolved
const prevCommit=execFileSync('git',['-C',baseline,'rev-parse','HEAD'],{encoding:'utf8'}).trim()
const proofSnapshot={canonical:canonical.size,supplementary:supplementary.size,deduplicatedExact:exact.size,canonicalLedgerSha256:sha(read(path.join(baseline,'sources/comparisons.json'))),supplementalLedgerSha256:sha(read(path.join(baseline,'sources/scope-evidence.json'))),newAdmissionsCredited:0}
const report={status:'proposal only; no active denominator or proof ledger change',policy,baselineCommit:prevCommit,baselineManifestSha256:sha(oldText),proposedManifestSha256:sha(pretty(manifest)),compilerScanSha256:sha(scanText),historicalStats:old.stats,proposedStats:newStats,oldDenominator,newDenominator,oldFivePercentGoal:Math.ceil(oldDenominator/20),newFivePercentGoal:Math.ceil(newDenominator/20),proofSnapshot,classificationByCategory:classificationCount,affectedFiles:Object.keys(fileDelta).length,perFileDelta:Object.fromEntries(Object.entries(fileDelta).sort(([a],[b])=>compare(a,b))),preservedHistoricalSourceRows:[...oldRows.values()].reduce((n,rs)=>n+rs.length,0)}
write('migration-report.json',pretty(report))
// Verify that existing translated task hashes and every old recognized target remain exact.
// Newly recognized signatures are translated with the pinned existing compiler-target translator,
// but remain awaiting a PA proof. No comparison, receipt or source coverage ledger is edited.
const {translation}=await import(pathToFileURL(path.join(baseline,'survey/translate.mjs')).href)
const targetRows=json(path.join(baseline,'sources/targets.json')),newTargets=[]
for(const [name,r] of declarations)if(r.classification==='arithmetic'){
 const {task,requires}=translation(r.ast)
 const taskText=JSON.stringify(task)+'\n'
 newTargets.push([name,sha(taskText),requires])
}
const allTargets=[...targetRows,...newTargets].sort((a,b)=>compare(a[0],b[0]))
assert.equal(allTargets.length,newStats.recognized)
assert.deepEqual(allTargets.filter(r=>!selected.has(r[0])),targetRows)
write('sources/targets.json','[\n'+allTargets.map(r=>JSON.stringify(r)).join(',\n')+'\n]\n')
write('new-recognized-targets.json',pretty(newTargets))
console.log(JSON.stringify({...report,perFileDelta:undefined},null,2))
