// The inventory is global. Search, filters and which proofs a contributor
// chooses to work on never change the denominator.
import assert from 'node:assert/strict'
import {json,read,sha,pretty,save,line,pin} from './environment.mjs'
import {receipt,paths} from './records.mjs'
import {refreshLibrary} from './library.mjs'
import {loadCatalog,sourceLink} from '../survey/catalog.mjs'
import {targets,checkTargets} from '../survey/targets.mjs'
import {checkComparisons} from '../survey/compare.mjs'
import {resolve} from 'node:path'
import {fileURLToPath} from 'node:url'

// Always round the lower bound down. A displayed lower bound must not
// exceed the exact fraction even when it is very small.
export function floorPercent(n,d){
  assert.ok(Number.isSafeInteger(n)&&Number.isSafeInteger(d)&&0<=n&&n<=d&&d>0)
  return (Number(10000000n*BigInt(n)/BigInt(d))/1e5).toFixed(5)
}
export function classify({verified,recognized,total}){
  if(verified>0&&total===verified)return 'matched'
  if(verified>0)return 'partial'
  if(recognized>0)return 'ready'
  return total?'unreviewed':'other'
}
export function inventory(){
  const catalog=loadCatalog()
  const {manifest,stats}=catalog
  assert.equal(manifest.scanner,sha(read('survey/Scan.lean')))
  const all=targets(catalog)
  checkTargets(all)
  const matches=checkComparisons(all)
  const compared=new Map(matches.map(r=>[r.name,r]))
  const files=[],grouped={}
  let verified=0,recognized=0,total=0,reviewedFiles=0,started=0
  for(const {path,key,decls} of catalog.files.values()){
    const count={path,key,verified:0,recognized:0,total:0,unknown:0,others:0}
    for(const [name,,kind,ast] of decls){
      if(kind==='d'){count.others++;continue}
      if(kind==='?')count.unknown++
      count.total++
      if(ast){
        count.recognized++
        if(compared.has(name)){
          assert.equal(all.get(name).path,path)
          count.verified++
        }
      }
    }
    count.state=classify(count)
    if(count.state==='matched')reviewedFiles++
    if(count.verified)started++
    files.push(count)
    verified+=count.verified
    recognized+=count.recognized
    total+=count.total
    grouped[key]=(grouped[key]||0)+1
  }
  assert.equal(total,stats.theorems+stats.unresolved)
  assert.equal(recognized,stats.recognized)
  assert.equal(verified,matches.length)
  assert.ok(total>=recognized&&recognized>=verified)
  files.sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0)
  const distinctStatements=new Set(matches.map(r=>r.task)).size
  const summary={distinctStatements,revision:manifest.revision,files:files.length,theorems:stats.theorems,unresolved:stats.unresolved,
    otherDeclarations:stats.others,total,verified,recognized,open:recognized-verified,unclassified:total-recognized,
    started,allTheoremsMatched:reviewedFiles,
    floorPercent:floorPercent(verified,total),recognizedPercent:floorPercent(verified,recognized)}
  return {catalog,all,files,grouped,summary,compared}
}

export function status({summary}){
  return {theory:'pa',peanis:pin,scope:'All source-indexed theorem declarations in pinned Mathlib plus unresolved names',
    ...summary,exactPAProvableDenominator:null,
    note:'The lower bound divides verified ports by all potential theorem slots. The recognized fraction concerns the current arithmetic grammar. Neither classifies PA provability.'}
}

export function lookup(data,name){
  const t=data.all.get(name)
  if(!t)return null
  const {id,statement,needs}=data.compared.get(name)||{}
  return {...t,source:sourceLink(t.path,t.line),state:id?'verified':'open',id,statement,needs:id?(needs??[]):undefined,files:id?paths(id):undefined}
}

export function snapshot(){
  const data=inventory()
  const {all,summary,files,grouped,compared}=data
  const {index,rows}=refreshLibrary()
  const matchById=new Map([...compared].map(([n,c])=>[c.id,n]))
  let explicit=0
  const names=index.names.map((row,i)=>{
    const name=matchById.get(row.name)||null
    const {ordinaryExportPremise}=receipt(row.name)
    if(ordinaryExportPremise)explicit++
    return [row.name,row.parameters,row.depends,name,Boolean(ordinaryExportPremise),rows[i][1]]
  })
  const goals=[...all.values()].map(x=>[x.name,x.path,x.line,x.task[1],x.requires,x.sha256,
    compared.get(x.name)?.id??null,compared.get(x.name)?.statement??null,compared.get(x.name)?.needs??[]])
  const outline=files.map(x=>[x.path,x.key,x.verified,x.recognized,x.total,x.unknown,x.others,x.state])
  return {header:{summary,grouped,files:outline,peanis:pin,lemmas:names.length,explicit},
    arithmetic:{goals},library:{names,definitions:json('formulas.json').definitions}}
}

export function pages(write=false){
  const data=snapshot()
  for(const [part,payload] of Object.entries(data)){
    const path='docs/'+part+'.js'
    const src='globalThis.Peanlib_'+part+'='+line(payload)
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
    '**'+data.header.lemmas+' standalone PA lemmas** · '+data.library.definitions.length+' predicate templates · **'+s.verified+' exact Mathlib matches** ('+s.distinctStatements+' distinct pinned formulas).',
    '',
    'Across the entire pinned tree, '+s.verified+' / '+s.total+' possible theorem slots gives a conservative floor of **'+s.floorPercent+'%**. The scanner recognizes '+s.recognized+' arithmetic targets, including '+s.open+' open proposals. '+s.unclassified+' potential targets remain unclassified.',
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
