// Local, pinned inventory shared by the scanner, tracker and CLI. The data
// files are ordinary JSON wrapped for script loading from a file:// URL.
import assert from 'node:assert/strict'
import {read,json,sha} from '../tools/environment.mjs'

export const revision='0df444a360eaa60ab8c11dca51a86af692955474'
export const repository='leanprover-community/mathlib4'
export const wrapper='globalThis.PeanlibIndex.add('
export const code=(key,rows)=>wrapper+JSON.stringify(key)+',[\n'+
  rows.map(row=>JSON.stringify(row)).join(',\n')+'\n])\n'

// A versioned additive repair must reconstruct every historical v1 chunk
// byte-for-byte, not merely claim the old counts. Proof receipts are unchanged.
export function catalogVersionInfo(manifest,files){
 const version=manifest.catalogVersion??1
 if(version===1)return {version:1,policy:'historical',historicalDenominator:manifest.stats.theorems+manifest.stats.unresolved,admitted:0}
 assert.equal(version,2,'Unsupported catalogue version')
 const historyText=read('sources/catalog-history/v1-mathlib.json'),history=JSON.parse(historyText)
 assert.equal(manifest.previousCatalog.version,1)
 assert.equal(sha(historyText),manifest.previousCatalog.manifestSha256)
 assert.deepEqual(history.stats,manifest.previousCatalog.stats)
 assert.equal(history.revision,manifest.revision)
 assert.equal(sha(read('sources/catalog-v2-admissions.json')),manifest.admissionSha256)
 const admissions=json('sources/catalog-v2-admissions.json'),added=new Map(),seen=new Set(),expected={...history.stats}
 const allowed=manifest.catalogPolicy==='core'?['handwritten','handwritten_multiline']:manifest.catalogPolicy==='aliases'?['handwritten','handwritten_multiline','explicit_alias']:manifest.catalogPolicy==='extended'?['handwritten','handwritten_multiline','explicit_alias','generated_translation']:[]
 assert.ok(allowed.length,'Unknown catalogue admission policy')
 for(const a of admissions){
  assert.ok(!added.has(a.source),'Repeated catalogue admission '+a.source)
  assert.ok(allowed.includes(a.category),'Admission outside chosen policy '+a.source)
  assert.ok(['arithmetic','nat','outside'].includes(a.classification))
  expected.theorems++;expected[a.classification==='arithmetic'?'recognized':a.classification]++
  added.set(a.source,a)
 }
 const grouped=new Map()
 for(const f of files.values()){
  const old=[]
  for(const d of f.decls){
   const a=added.get(d[0])
   if(!a){old.push(d);continue}
   assert.ok(!seen.has(a.source),'Repeated actual admission '+a.source)
   assert.equal(a.module,'Mathlib.'+f.path.replaceAll('/','.'))
   assert.equal(d[1],a.source_line);assert.equal(d[2],'t');assert.equal(d[4],a.classification)
   seen.add(a.source)
  }
  if(!grouped.has(f.key))grouped.set(f.key,[])
  grouped.get(f.key).push([f.path,f.blob,f.imports,old])
 }
 assert.equal(seen.size,added.size)
 assert.deepEqual([...grouped.keys()].sort(),Object.keys(history.chunks).sort())
 for(const [key,rows] of grouped)assert.equal(sha(code(key,rows)),history.chunks[key],'Historical row mutation '+key)
 assert.deepEqual(manifest.stats,expected)
 return {version:2,policy:manifest.catalogPolicy,historicalDenominator:history.stats.theorems+history.stats.unresolved,admitted:added.size}
}

export function loadCatalog(){
  const manifest=json('sources/mathlib.json')
  assert.equal(manifest.repository,repository)
  assert.equal(manifest.revision,revision)
  const files=new Map(),candidates=new Map(),stats={files:0,theorems:0,unresolved:0,others:0,recognized:0,nat:0,outside:0}
  for(const [key,hash] of Object.entries(manifest.chunks)){
    assert.match(key,/^[a-zA-Z0-9_]+$/)
    const src=read('docs/catalog/'+key+'.js')
    assert.equal(sha(src),hash,key+' catalog hash differs')
    const [slug,rows]=JSON.parse('['+src.slice(wrapper.length,-2)+']')
    assert.equal(key,slug)
    assert.equal(src,code(key,rows))
    for(const [path,blob,imports,decls] of rows){
      assert.ok(!files.has(path))
      assert.match(blob,/^[0-9a-f]{40}$/)
      stats.files++
      for(const [name,line,kind,ast,cls] of decls){
        assert.ok(Number.isSafeInteger(line)&&line>0)
        assert.ok(['t','d','?'].includes(kind))
        if(kind==='t'){
          stats.theorems++
          assert.ok(['arithmetic','nat','outside'].includes(cls),'Missing classification '+name)
          if(cls==='arithmetic'){
            assert.ok(ast)
            assert.ok(!candidates.has(name),'Ambiguous candidate '+name)
            candidates.set(name,{name,line,path,ast})
            stats.recognized++
          }else{
            assert.equal(ast,null)
            stats[cls]++
          }
        }else if(kind==='?')stats.unresolved++
        else stats.others++
      }
      files.set(path,{path,blob,imports,decls,key})
    }
  }
  assert.equal(stats.theorems,stats.recognized+stats.nat+stats.outside)
  assert.deepEqual(stats,manifest.stats)
  for(const {imports} of files.values())
    for(const path of imports)assert.ok(files.has(path),'Missing imported source '+path)
  return {manifest,files,candidates,stats,version:catalogVersionInfo(manifest,files)}
}
export const sourceLink=(path,line)=>'https://github.com/'+repository+'/blob/'+revision+
  '/Mathlib/'+path.split('/').map(encodeURIComponent).join('/')+'.lean'+(line?'#L'+line:'')
