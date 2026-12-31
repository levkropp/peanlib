// The inventory is global. Search, filters and which proofs a contributor
// chooses to work on never change the denominator.
import assert from 'node:assert/strict'
import {json,read,sha,pretty,save,line,pin} from './environment.mjs'
import {receipt,paths} from './records.mjs'
import {refreshLibrary} from './library.mjs'
import {loadCatalog,sourceLink} from '../survey/catalog.mjs'
import {arithmeticFor} from './natural.mjs'
import {targets,checkTargets,counterparts} from '../survey/targets.mjs'
import {typeDependencies} from '../survey/type-dependencies.mjs'
import {checkComparisons} from '../survey/compare.mjs'
import {resolve} from 'node:path'
import {fileURLToPath} from 'node:url'
import {supplementalCoverage,combinedCoverage} from './scope-coverage.mjs'
import {buildLandmarks} from './landmarks.mjs'
import {semanticCoverage} from './semantic-evidence.mjs'

// Always round the lower bound down. A displayed lower bound must not
// exceed the exact fraction even when it is very small.
export function floorPercent(n,d){
  assert.ok(Number.isSafeInteger(n)&&Number.isSafeInteger(d)&&0<=n&&n<=d&&d>0)
  return (Number(10000000n*BigInt(n)/BigInt(d))/1e5).toFixed(5)
}
export function classify({verified,recognized,total,paOnly=0,nat=0}){
  if(verified>0&&total===verified)return 'matched'
  if(verified>0)return 'partial'
  if(paOnly>0)return 'counterpart'
  if(recognized>0)return 'ready'
  if(nat>0)return 'nat'
  return total?'outside':'other'
}
export function canonicalInventory(){
  const catalog=loadCatalog()
  const {manifest,stats}=catalog
  assert.equal(manifest.scanner,sha(read('survey/Scan.lean')))
  const all=targets(catalog)
  checkTargets(all)
  const matches=checkComparisons(all)
  const compared=new Map(matches.map(r=>[r.name,r]))
  const translated=counterparts(all),typeAxioms=typeDependencies(all)
  for(const [name,r] of compared){
    assert.deepEqual(r.axioms,[],'The exported theorem must have zero axioms')
    assert.deepEqual(r.premises,[],'The comparison must have no added premise')
    assert.equal(r.exactName,'Peanlib.AsMathlib.'+r.id)
    assert.deepEqual(typeAxioms.get(name),r.normalized?r.typeAxioms:[],'Unexpected source type dependency for '+name)
    assert.equal(Boolean(r.exactView),r.normalized)
  }
  for(const [name,id] of translated){
    const r=receipt(id),target=all.get(name)
    assert.equal(r.theory,'pa')
    assert.equal(r.sha256.task,target.sha256,'Counterpart must prove the pinned translation of '+name)
    assert.deepEqual(json(paths(id).task),target.task)
    assert.ok(!compared.has(name))
  }
  return {catalog,all,compared,translated,typeAxioms}
}
export function inventory(){
  const {catalog,all,compared,translated,typeAxioms}=canonicalInventory()
  const {manifest,stats}=catalog,matches=[...compared.values()]
  const files=[],grouped={}
  let verified=0,recognized=0,total=0,nat=0,outside=0,reviewedFiles=0,started=0
  for(const {path,key,decls} of catalog.files.values()){
    const count={path,key,verified:0,paOnly:0,recognized:0,total:0,unknown:0,others:0,nat:0,outside:0}
    for(const [name,,kind,ast,cls] of decls){
      if(kind==='d'){count.others++;continue}
      if(kind==='?')count.unknown++
      count.total++
      if(cls==='arithmetic'){
        assert.ok(ast)
        count.recognized++
        if(compared.has(name)){
          assert.equal(all.get(name).path,path)
          count.verified++
        }else if(translated.has(name))count.paOnly++
      }else if(cls==='nat')count.nat++
      else if(cls==='outside')count.outside++
      else assert.equal(kind,'?','Missing classification for '+name)
    }
    count.state=classify(count)
    if(count.state==='matched')reviewedFiles++
    if(count.verified)started++
    files.push(count)
    verified+=count.verified
    recognized+=count.recognized
    total+=count.total
    nat+=count.nat
    outside+=count.outside
    grouped[key]=(grouped[key]||0)+1
  }
  assert.equal(total,stats.theorems+stats.unresolved)
  assert.equal(total,recognized+nat+outside+stats.unresolved)
  assert.equal(recognized,stats.recognized)
  assert.equal(nat,stats.nat)
  assert.equal(outside,stats.outside)
  assert.equal(verified,matches.length)
  const paOnly=translated.size,awaitingProof=recognized-verified-paOnly
  assert.ok(total>=recognized&&awaitingProof>=0)
  assert.equal(files.reduce((n,f)=>n+f.paOnly,0),paOnly)
  files.sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0)
  const distinctStatements=new Set(matches.map(r=>r.task)).size
  const summary={distinctStatements,revision:manifest.revision,files:files.length,theorems:stats.theorems,unresolved:stats.unresolved,
    otherDeclarations:stats.others,total,verified,recognized,nat,outside,open:recognized-verified,
    typeDependencies:[...typeAxioms.values()].filter(deps=>deps.length).length,
    normalized:matches.filter(m=>m.normalized).length,
    started,paOnly,awaitingProof,allTheoremsMatched:reviewedFiles,
    floorPercent:floorPercent(verified,total),recognizedPercent:floorPercent(verified,recognized)}
  const supplemental=supplementalCoverage(catalog,compared,translated)
  summary.supplementalExact=supplemental.exact.length
  summary.supplementalNormalized=supplemental.exact.filter(r=>r.exact.normalized).length
  summary.totalNormalized=summary.normalized+summary.supplementalNormalized
  summary.supplementalAwaitingMatch=supplemental.pending.length
  Object.assign(summary,combinedCoverage(all,compared,translated,supplemental))
  summary.catalogVersion=catalog.version.version
  summary.catalogPolicy=catalog.version.policy
  summary.historicalSourceSlots=catalog.version.historicalDenominator
  summary.catalogAddedSlots=catalog.version.admitted
  summary.globalFloorPercent=floorPercent(summary.totalVerified,total)
  summary.coverageGoalPercent=10
  summary.coverageGoalTarget=Math.ceil(total*summary.coverageGoalPercent/100)
  const semantic=semanticCoverage(catalog,new Set([...compared.keys(),...supplemental.exact.map(r=>r.name)]))
  summary.semanticEquivalences=semantic.length
  return {catalog,all,files,grouped,summary,compared,translated,typeAxioms,supplemental,semantic}
}

export function status({summary}){
  return {theory:'pa',peanis:pin,scope:'All source-indexed theorem declarations in pinned Mathlib plus unresolved names',
    ...summary,exactPAProvableDenominator:null,
    note:'The pinned inventory lower bound divides deduplicated canonical and supplemental exact ports by all indexed possible theorem slots. This is not an exhaustive census of Mathlib theorem declarations; the source index omission audit is tracked separately. Canonical grammar counts are retained for research. Verified semantic equivalents are counted separately and never enter the exact lower bound. Combined pending counts exclude any source already proved at its exact Lean type; the direct-open count excludes all PA certificates. Each slot is classified syntactically as arithmetic, nat or outside; these classes describe the inventory grammar, not PA provability.'}
}

export function lookup(data,name){
  const extra=data.supplemental?.exact.find(r=>r.name===name)
  if(extra&&!data.compared.has(name))return {name,path:extra.path,line:extra.line,source:sourceLink(extra.path,extra.line),
    task:json(extra.taskPath),sha256:extra.task,state:'verified',supplemental:true,canonicalLemma:false,sourceCertificate:true,receiptState:'exact',
    ...(extra.exact.normalized?{mathlibTypeAxioms:extra.exact.source_type_axioms}:{}),
    exact:{name:extra.exact.theorem,axioms:extra.exact.axioms,premises:extra.exact.additional_premises,kernel:'defeq',freshImport:true,
      ...(extra.exact.normalized?{normalized:true,view:extra.exact.normalized_type,freshCheckKind:extra.exact.fresh_check_kind}:{})},
    files:{task:extra.taskPath,proof:extra.proofPath,replay:extra.replayPath,evidence:extra.evidencePath,comparison:extra.exact.comparison_path,freshImport:extra.exact.fresh_import_path,
      ...(extra.exact.fresh_import_report_path?{freshImportReport:extra.exact.fresh_import_report_path}:{})}}
  const semantic=data.semantic?.find(r=>r.name===name)
  const pending=data.supplemental?.pending.find(r=>r.name===name)
  if(pending&&!data.compared.has(name)&&!data.translated.has(name))return {name,path:pending.path,line:pending.line,source:sourceLink(pending.path,pending.line),
    task:json(pending.taskPath),sha256:pending.task,state:'open',supplemental:true,canonicalLemma:false,sourceCertificate:false,receiptState:'awaiting-match',
    counterpart:{supplemental:true,exactType:false,theory:'pa',taskSHA256:pending.task},
    ...(semantic?{semantic,countsTowardExactCoverage:false}:{}),
    files:{task:pending.taskPath,proof:pending.proofPath,replay:pending.replayPath,evidence:pending.evidencePath}}
  if(semantic)return {name,path:semantic.path,line:semantic.line,source:sourceLink(semantic.path,semantic.line),
    task:json(semantic.taskPath),sha256:semantic.taskSHA256,state:'semantic-equivalent',canonicalLemma:false,sourceCertificate:false,
    receiptState:'semantic-equivalence-only',countsTowardExactCoverage:false,mathlibTypeAxioms:semantic.rawTypeAxioms,semantic,
    files:{task:semantic.taskPath,proof:semantic.proofPath,replay:semantic.replayPath,evidence:semantic.evidencePath,
      semantic:semantic.recordPath,interpretation:semantic.readmePath,freshAudit:semantic.freshLogPath}}
  const t=data.all.get(name)
  if(!t)return null
  const {id,statement,needs,exactName,normalized,exactView,axioms,premises}=data.compared.get(name)||{}
  const candidate=data.translated.get(name)
  const counterpart=candidate?{id:candidate,files:paths(candidate),exactType:false,
    theory:'pa',taskSHA256:t.sha256}:undefined
  return {...t,source:sourceLink(t.path,t.line),mathlibTypeAxioms:data.typeAxioms.get(name),
    state:id?'verified':'open',id,statement,sourceCertificate:Boolean(id),canonicalLemma:Boolean(id),
    exact:id?{name:exactName,normalized,axioms,premises,kernel:'defeq',...(exactView?{view:exactView}:{})}:undefined,
    needs:id?(needs??[]):undefined,files:id?paths(id):undefined,counterpart}
}

// The initial source inspector is a single known file. Embed just its
// checked source row and aligned research metadata in the generated header
// rather than downloading the entire Data catalog on every first visit.
function initialSourceShard(catalog){
 const file=catalog.files.get('Data/Nat/Dist')
 if(!file)return null
 const wrapper='globalThis.PeanlibScopeCatalog.add('
 const src=read('docs/scope-catalog/'+file.key+'.js').trimEnd()
 assert.ok(src.startsWith(wrapper)&&src.endsWith(');'),'Unexpected scope catalog wrapper')
 const [key,rows]=JSON.parse('['+src.slice(wrapper.length,-2)+']')
 assert.equal(key,file.key)
 const matches=rows.filter(([path])=>path===file.path)
 assert.equal(matches.length,1,'Missing or duplicate initial scope row')
 assert.equal(matches[0][1].length,file.decls.length,'Initial scope/source row mismatch')
 return {revision:catalog.manifest.revision,source:[file.path,file.blob,file.imports,file.decls],scope:matches[0]}
}
// All exact proof validation still runs through inventory(). Only its
// browser representation changes: the initial header needs source identity
// and state, not task/replay/evidence hashes or normalized type text for
// every source. Keep the full audited records in lazily loaded group chunks.
function supplementalBrowserData(catalog,supplemental){
 const groups=Object.fromEntries(Object.keys(catalog.manifest.chunks).map(key=>[key,{exact:[],pending:[]}]))
 const overlay={exact:[],pending:[],detailChunks:{}}
 for(const state of ['exact','pending'])for(const row of supplemental[state]){
  const file=catalog.files.get(row.path)
  assert.ok(file&&Object.hasOwn(groups,file.key),'Unknown supplemental detail group '+row.path)
  overlay[state].push({name:row.name,path:row.path,line:row.line})
  groups[file.key][state].push(row)
 }
 const details={}
 for(const [key,payload] of Object.entries(groups)){
  // Include a version token in the header and chunk to detect independently
  // cached generations. All original proof artifact paths/hashes stay intact.
  const token=sha(line(payload))
  overlay.detailChunks[key]=token
  details[key]={token,payload}
 }
 return {overlay,details}
}
export function snapshot(){
  const data=inventory()
  const {all,summary,files,grouped,compared,translated}=data
  const {index,rows,auditedPremises}=refreshLibrary()
  const matchById=new Map([...compared].map(([n,c])=>[c.id,n]))
  const translatedById=new Map([...translated].map(([n,id])=>[id,n]))
  let explicit=0
  const names=index.names.map((row,i)=>{
    const name=matchById.get(row.name)||null
    assert.ok(auditedPremises.has(row.name),'Missing audited library receipt '+row.name)
    const ordinaryExportPremise=auditedPremises.get(row.name)
    if(ordinaryExportPremise)explicit++
    return [row.name,row.parameters,row.depends,name,Boolean(ordinaryExportPremise),rows[i][1],
      translatedById.get(row.name)??null,Boolean(arithmeticFor(rows[i][1]))]
  })
  const goals=[...all.values()].map(x=>[x.name,x.path,x.line,x.task[1],x.requires,x.sha256,
    compared.get(x.name)?.id??null,compared.get(x.name)?.statement??null,compared.get(x.name)?.needs??[],translated.get(x.name)??null,data.typeAxioms.get(x.name),compared.get(x.name)?.exactView??null])
  const outline=files.map(x=>[x.path,x.key,x.verified,x.recognized,x.total,x.unknown,x.others,x.state,x.paOnly,x.nat,x.outside])
  const supplemental=supplementalBrowserData(data.catalog,data.supplemental)
  return {header:{summary,grouped,files:outline,peanis:pin,lemmas:names.length,explicit,supplemental:supplemental.overlay,semantic:data.semantic,home:initialSourceShard(data.catalog)},
    arithmetic:{goals},library:{names,definitions:json('formulas.json').definitions},landmarks:buildLandmarks(data),supplementalDetails:supplemental.details}
}

export function pages(write=false){
  const data=snapshot()
  const {supplementalDetails,...primary}=data
  for(const [part,payload] of Object.entries(primary)){
    const path='docs/'+part+'.js'
    const src='globalThis.Peanlib_'+part+'='+line(payload)
    if(write)save(path,src)
    assert.ok(read(path)===src,'Stale '+path)
  }
  for(const [key,{token,payload}] of Object.entries(supplementalDetails)){
    assert.match(key,/^[a-zA-Z0-9_]+$/)
    const path='docs/supplemental-detail/'+key+'.js'
    const src='globalThis.PeanlibSupplementalDetails.add('+JSON.stringify(key)+','+JSON.stringify(token)+','+JSON.stringify(payload)+');\n'
    if(write)save(path,src)
    assert.ok(read(path)===src,'Stale '+path)
  }
  const special="'use strict'\n// Generated from tools/parse.mjs and tools/specialize.mjs.\nglobalThis.PeanlibTerms=(()=>{\n"+
    read('tools/parse.mjs').replaceAll('export function','function')+
    read('tools/specialize.mjs').replaceAll('export function','function')+'return {parse,specialize,expand}\n})()\n'
  if(write)save('docs/specialize.js',special)
  assert.ok(read('docs/specialize.js')===special,'Stale browser specialization')
  const s=data.header.summary
  const current=read('README.md')
  const generated=[
    '<!-- progress:start -->',
    '**'+data.header.lemmas+' standalone PA library lemmas** · '+data.library.definitions.length+' predicate templates · **'+s.totalVerified+' verified Mathlib source types** ('+s.verified+' canonical + '+s.supplementalExact+' supplementary exact ports).',
    '',
    'Within the frozen pinned source inventory'+(s.catalogVersion>1?' v'+s.catalogVersion+' ('+s.catalogPolicy+' policy; v1 historical denominator '+s.historicalSourceSlots+')':'')+', '+s.totalVerified+' / '+s.total+' indexed possible theorem slots gives a conservative floor of **'+s.globalFloorPercent+'%**. The canonical grammar has '+s.verified+' exact matches ('+s.distinctStatements+' distinct pinned formulas). The scanner recognizes '+s.recognized+' arithmetic targets. Every source-indexed theorem slot is classified: '+s.nat+' are first-order statements about Nat outside the current grammar, '+s.outside+' require interpretation beyond the current Nat grammar, and '+s.unresolved+' names remain unresolved. Classification describes the current inventory grammar, not PA provability.',
    '',
    '**'+s.totalNormalized+'** verified source ports use axiom-free normalized theorems at definitionally equal original types ('+s.normalized+' canonical + '+s.supplementalNormalized+' supplementary). '+s.totalAwaitingMatch+' PA translations await exact comparison. '+s.totalDirectAwaitingProof+' recognized targets await a PA proof. Only exact matches count toward the percentage.',
    '',
    '**'+s.semanticEquivalences+'** separately verified PA semantic equivalents; each has a complete original proposition equivalence and zero-axiom PA target, but is excluded from the exact-port percentage.',
    '<!-- progress:end -->'
  ].join('\n')
  const updated=current.replace(/<!-- progress:start -->[\s\S]*?<!-- progress:end -->/,generated)
  assert.ok(updated.includes(generated))
  if(write&&updated!==current)save('README.md',updated)
  assert.ok(read('README.md')===updated,'Regenerate README coverage')
  return data
}
if(process.argv[1]&&resolve(process.argv[1])===fileURLToPath(import.meta.url)){
  const [cmd='status']=process.argv.slice(2)
  assert.ok(['status','--write','--check'].includes(cmd))
  if(cmd==='status')console.log(pretty(status(inventory())).trimEnd())
  else console.log(pages(cmd==='--write').header.summary)
}
