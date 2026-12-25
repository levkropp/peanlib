// Make the complete normalized type explicit in the saved theorem declaration.
// The proof body remains unchanged except introducing the now explicit binders.
import {writeFileSync} from 'node:fs'
import {join,resolve} from 'node:path'
import {read,json,here,sha,pretty} from '../tools/environment.mjs'
import assert from 'node:assert/strict'
const stage=resolve(process.argv[2]),rows=json('survey/finite-data/normalized-list-fold-fragment.json').entries
const intros={sum_const:'m n',length_sum:'l h',head_tail_sum:'l',head_le_sum:'l',tail_sum:'l',sum_mod:'l m'}
for(const entry of rows){
 if(!entry.normalized)continue
 const e=entry.paCertificate.exact_import,key=e.theorem.split('.').at(-1).replace(/^exact_/,''),id='scope_list_'+key
 assert.ok(intros[key],entry.source)
 const family=e.comparison_path.includes('/list-sums/')?'list-sums':'list-fold-more'
 const frag=`survey/finite-data/${family}/evidence-fragment-${key}.json`,comp=read(e.comparison_path)
 let src=comp
 if(!src.includes(entry.normalizedType)){
  const pattern=new RegExp('^theorem exact_'+key+'[^\\n]* := by$','m')
  assert.ok(pattern.test(src),entry.source+' missing existing theorem header')
  const header='theorem exact_'+key+' : '+entry.normalizedType+' := by\n  intro '+intros[key]
  src=src.replace(pattern,header)
  const generator=family==='list-sums'?'survey/scope-list-sums-compare.mjs':'survey/scope-list-fold-more-compare.mjs'
  let code=read(generator)
  assert.ok(pattern.test(code),entry.source+' missing generator theorem header')
  code=code.replace(pattern,header);writeFileSync(here(generator),code)
 }
 writeFileSync(here(e.comparison_path),src);writeFileSync(join(stage,id,'FiniteExact.lean'),src)
 entry.bridgeSHA256=sha(src);e.comparison_sha256=sha(src)
 writeFileSync(here(frag),pretty(entry))
 console.log(entry.source+' complete normalized type now explicit')
}
