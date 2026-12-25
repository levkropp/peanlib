// Local, pinned inventory shared by the scanner, tracker and CLI. The data
// files are ordinary JSON wrapped for script loading from a file:// URL.
import assert from 'node:assert/strict'
import {read,json,sha} from '../tools/environment.mjs'

export const revision='0df444a360eaa60ab8c11dca51a86af692955474'
export const repository='leanprover-community/mathlib4'
export const wrapper='globalThis.PeanlibIndex.add('
export const code=(key,rows)=>wrapper+JSON.stringify(key)+',[\n'+
  rows.map(row=>JSON.stringify(row)).join(',\n')+'\n])\n'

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
  return {manifest,files,candidates,stats}
}
export const sourceLink=(path,line)=>'https://github.com/'+repository+'/blob/'+revision+
  '/Mathlib/'+path.split('/').map(encodeURIComponent).join('/')+'.lean'+(line?'#L'+line:'')
