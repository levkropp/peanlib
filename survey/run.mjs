// Run with a clean, built Mathlib checkout, including .ilean files. The
// optional survey has no role in accepting, linking or replaying a proof.
import assert from 'node:assert/strict'
import {join} from 'node:path'
import {readFileSync,mkdirSync,existsSync,readdirSync} from 'node:fs'
import {here,save,read,sha,pretty,git,run} from '../tools/environment.mjs'
import {checkout,environment} from './workspace.mjs'
import {leanPin} from '../tools/records.mjs'
import {revision,repository,code,loadCatalog} from './catalog.mjs'

const flags=process.argv.slice(2)
assert.ok(flags.every(f=>['--write','--reuse-scan','--lean-path'].includes(f)))
const write=flags.includes('--write')
leanPin()
const root=checkout()
const previousManifest=jsonSafe('sources/mathlib.json')
function jsonSafe(file){return existsSync(here(file))?JSON.parse(read(file)):null}
const v2=previousManifest?.catalogVersion===2
const admissions=v2?JSON.parse(read('sources/catalog-v2-admissions.json')):[]
const additionsByModule=new Map()
if(v2){
  assert.equal(sha(read('sources/catalog-v2-admissions.json')),previousManifest.admissionSha256)
  assert.equal(sha(read('sources/catalog-history/v1-mathlib.json')),previousManifest.previousCatalog.manifestSha256)
  const names=new Set()
  for(const a of admissions){
    assert.ok(!names.has(a.source));names.add(a.source)
    if(!additionsByModule.has(a.module))additionsByModule.set(a.module,[])
    additionsByModule.get(a.module).push(a)
  }
}
const sources=git(root,'-c','core.quotePath=false','ls-tree','-r','HEAD','--','Mathlib').split('\n')
  .filter(row=>row.endsWith('.lean')).map(row=>{
    const [,blob,path]=/^100644 blob ([a-f0-9]{40})\tMathlib\/(.+)\.lean$/.exec(row)
    return {path,blob,module:'Mathlib.'+path.replaceAll('/','.')}
  })
assert.ok(sources.length>0)
const srcpath=new Map(sources.map(({path,module})=>[module,path]))
assert.equal(srcpath.size,sources.length)
const wrapper=git(root,'rev-parse','HEAD:Mathlib.lean')
const umbrella=readFileSync(join(root,'Mathlib.lean'),'utf8').replaceAll('\r','')
const imports=new Set([...umbrella.matchAll(/^public import (Mathlib\.[^\s]+)$/gm)].map(m=>m[1]))
assert.deepEqual(imports,new Set(srcpath.keys()),'Mathlib root differs from tracked Lean source tree')
mkdirSync(here('.work'),{recursive:true})
if(!flags.includes('--reuse-scan')){
  console.log(run('lean',['survey/Scan.lean'],{env:environment(root,flags.includes('--lean-path'))}).trim())
}
const rows=read('.work/declarations.ndjson').trimEnd().split('\n').map(JSON.parse)
const table=new Map(rows)
assert.equal(table.size,rows.length)
assert.deepEqual(new Set(table.keys()),new Set(['Mathlib',...srcpath.keys()]))
const chunks=new Map()
const stats={files:0,theorems:0,unresolved:0,others:0,recognized:0,nat:0,outside:0}
const order=(a,b)=>a<b?-1:a>b?1:0
const ilean=module=>JSON.parse(readFileSync(join(root,'.lake','build','lib','lean',module.replaceAll('.','/')+'.ilean'),'utf8'))
assert.deepEqual(Object.keys(ilean('Mathlib').decls),[],'Additional root declarations need a scope review')
for(const {path,blob,module} of sources){
  const index=ilean(module)
  assert.equal(index.module,module,path)
  assert.equal(index.version,5,'Unexpected .ilean format')
  const signatures=table.get(module)
  const info=new Map(signatures.map(s=>[s[0],s]))
  const imports=index.directImports.map(([n])=>n).filter(n=>n.startsWith('Mathlib.'))
    .map(n=>{assert.ok(srcpath.has(n),n);return srcpath.get(n)}).sort(order)
  const decls=[]
  stats.files++
  for(const [name,loc] of Object.entries(index.decls)){
    const s=info.get(name)
    const kind=s?.[1]??'?'
    const line=loc[4]+1
    const ast=s?.[2]??null
    let cls=null
    if(kind==='t'){
      stats.theorems++
      cls=s?.[3]
      assert.ok(['arithmetic','nat','outside'].includes(cls),name+' has no classification')
      if(cls==='arithmetic'){assert.ok(ast);stats.recognized++}
      else{assert.equal(ast,null);stats[cls]++}
    }else if(kind==='?')stats.unresolved++
    else stats.others++
    decls.push(cls?[name,line,kind,ast,cls]:[name,line,kind])
  }
  // Version 2 additions are frozen exact-name/source-range admissions.
  // Reclassify from the current pinned compiler signature scan, never trust
  // the catalogue claim or count a source merely because an alias exists.
  for(const a of additionsByModule.get(module)??[]){
    assert.ok(!Object.hasOwn(index.decls,a.source),'Admission already in v1 location map '+a.source)
    const row=info.get(a.source)
    assert.ok(row&&row[1]==='t','Missing actual theorem signature '+a.source)
    assert.equal(row[3],a.classification)
    assert.ok(['arithmetic','nat','outside'].includes(row[3]))
    const ast=row[2]??null
    assert.equal(Boolean(ast),row[3]==='arithmetic')
    decls.push([a.source,a.source_line,'t',ast,row[3]])
    stats.theorems++
    if(row[3]==='arithmetic')stats.recognized++;else stats[row[3]]++
  }
  decls.sort((a,b)=>a[1]-b[1]||order(a[0],b[0]))
  const key=path.includes('/')?path.split('/')[0]:'Root'
  assert.match(key,/^[A-Za-z0-9_]+$/)
  if(!chunks.has(key))chunks.set(key,[])
  chunks.get(key).push([path,blob,imports,decls])
}
assert.equal(stats.theorems,stats.recognized+stats.nat+stats.outside)
function check(file,src){
  if(write)save(file,src)
  assert.ok(existsSync(here(file))&&read(file)===src,'Stale '+file)
}
const manifest={repository,revision,lean:'4.33.1',root:wrapper,scanner:sha(read('survey/Scan.lean')),stats,chunks:{}}
if(v2)Object.assign(manifest,{catalogVersion:2,catalogPolicy:previousManifest.catalogPolicy,previousCatalog:previousManifest.previousCatalog,admissionSha256:previousManifest.admissionSha256})
for(const [key,group] of [...chunks].sort(([x],[y])=>order(x,y))){
  const text=code(key,group)
  manifest.chunks[key]=sha(text)
  check('docs/catalog/'+key+'.js',text)
}
assert.deepEqual(readdirSync(here('docs/catalog')).sort(),Object.keys(manifest.chunks).map(k=>k+'.js').sort())
check('sources/mathlib.json',pretty(manifest))
console.log(loadCatalog().stats)
