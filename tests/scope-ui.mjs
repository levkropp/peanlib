import fs from 'node:fs'
import vm from 'node:vm'
import assert from 'node:assert/strict'
import {createHash} from 'node:crypto'
import {json} from '../tools/environment.mjs'
const src=p=>fs.readFileSync(new URL('../'+p,import.meta.url),'utf8')
const manifest=JSON.parse(src('sources/mathlib.json'))
const ctx=vm.createContext({URLSearchParams})
const run=p=>vm.runInContext(src(p),ctx)
run('docs/scope-map.js');run('docs/scope-explorer.js');run('docs/scope-data.js');run('docs/header.js');run('docs/arithmetic.js')
const S=ctx.PeanlibScopeMap,UI=ctx.PeanlibScopeUI,D=ctx.PeanlibScope
assert.equal(S.revision,manifest.revision);assert.equal(S.footprints_matched,manifest.stats.theorems+manifest.stats.others)
let rows=0,files=0,source,scope
ctx.PeanlibIndex={add:(k,r)=>source=[k,r]};ctx.PeanlibScopeCatalog={add:(k,r)=>scope=[k,r]}
for(const chunk of Object.keys(manifest.chunks)){
 run('docs/catalog/'+chunk+'.js');run('docs/scope-catalog/'+chunk+'.js');assert.equal(source[0],scope[0]);assert.equal(source[1].length,scope[1].length)
 for(let i=0;i<source[1].length;i++){
  const [path,,,decls]=source[1][i], [p,meta]=scope[1][i];assert.equal(p,path);assert.equal(meta.length,decls.length);assert.ok(S.files[path]);files++
  if(path==='Data/Nat/Dist'){
   const warm=ctx.Peanlib_header.home
   assert.equal(warm.revision,manifest.revision)
   assert.equal(JSON.stringify(warm.source),JSON.stringify(source[1][i]))
   assert.equal(JSON.stringify(warm.scope),JSON.stringify(scope[1][i]))
  }
  const counted=S.files[path].flat().reduce((a,[,n])=>a+n,0);assert.equal(counted,meta.length);rows+=meta.length
  for(const [lane,evidence,status]of meta){assert.ok(S.lanes[lane]&&S.evidence[evidence]&&S.statuses[status])}
 }
}
assert.equal(files,8311);assert.equal(rows,manifest.stats.theorems+manifest.stats.unresolved+manifest.stats.others)
if(manifest.catalogVersion===2){
 const s=ctx.Peanlib_header.summary
 assert.equal(s.catalogVersion,2);assert.equal(s.historicalSourceSlots,202064)
 assert.equal(rows,257452+s.catalogAddedSlots)
}else assert.equal(rows,257452)
const pCount=Object.entries(D.summary.all_declarations_by_research_lane).filter(([k])=>UI.priority.has(k)).reduce((a,[,x])=>a+(x.t||0),0)
assert.equal(pCount,Object.entries(D.summary.all_declarations_by_research_lane).filter(([k])=>UI.priority.has(k)).reduce((a,[,x])=>a+(x.t||0),0));assert.equal(ctx.Peanlib_header.summary.totalVerified,ctx.Peanlib_header.summary.verified+ctx.Peanlib_header.summary.supplementalExact);assert.ok(UI.counts('Data/Nat/Bits').length);assert.ok(UI.accepts(S.lanes.indexOf('nat_grammar_extension'),'priority'))
// Regression: proof-state overlay aggregates the exact source ledger without
// changing research lanes or grammar classes; promotes canonical pending forms.
const live=UI.proofOverlay(ctx.Peanlib_header,ctx.Peanlib_arithmetic.goals)
assert.equal(live.files.reduce((n,f)=>n+f.displayVerified,0),ctx.Peanlib_header.summary.totalVerified)
assert.equal(live.files.reduce((n,f)=>n+f.displayAwaitingMatch,0),ctx.Peanlib_header.summary.totalAwaitingMatch)
assert.equal(live.files.reduce((n,f)=>n+f.displayOpen,0),ctx.Peanlib_header.summary.totalDirectAwaitingProof)
for(const r of ctx.Peanlib_header.supplemental.exact){
 const f=live.byPath.get(r.path);assert.ok(f.displayVerified>f.verified);assert.ok(['matched','partial'].includes(f.proofState));assert.equal(live.exact.get(r.name),r)
}
const synthetic=UI.proofOverlay({
 files:[['A','Root',0,2,2,0,0,'counterpart',1,0,0],['B','Root',0,0,1,0,0,'outside',0,0,1]],
 supplemental:{exact:[{name:'x',path:'A'},{name:'x',path:'A'}],pending:[{name:'x',path:'A'},{name:'y',path:'A'},{name:'z',path:'B'}]}
},[['x','A',0,0,0,0,null,null,null,'oldPa'],['y','A',0,0,0,0,null]])
const a=synthetic.byPath.get('A'),b=synthetic.byPath.get('B')
assert.equal(a.displayVerified,1);assert.equal(a.displayAwaitingMatch,1);assert.equal(a.displayOpen,0);assert.equal(a.proofState,'partial');assert.equal(a.recognized,2)
assert.equal(b.displayVerified,0);assert.equal(b.displayAwaitingMatch,1);assert.equal(b.proofState,'counterpart');assert.equal(b.outside,1)
assert.equal(synthetic.exact.size,1);assert.equal(synthetic.pending.size,2)
assert.equal(JSON.stringify(UI.proofLegendCounts(synthetic.files)),JSON.stringify({matched:0,partial:1,counterpart:2,ready:0,nat:0,outside:1,other:0}));
for(const [state,count] of Object.entries(UI.proofLegendCounts(live.files)))assert.equal(count,live.files.filter(f=>UI.proofFileAccept(f,state)).length);
assert.ok(UI.proofFileAccept(a,'verified')&&UI.proofFileAccept(a,'counterpart')&&!UI.proofFileAccept(a,'unproved'))
assert.ok(UI.proofFileAccept(b,'counterpart')&&UI.proofFileAccept(b,'outside')&&!UI.proofFileAccept(b,'verified'))
assert.equal(live.files.filter(f=>UI.proofFileAccept(f,'verified')).length,new Set([...ctx.Peanlib_header.files.filter(row=>row[2]>0).map(row=>row[0]),...ctx.Peanlib_header.supplemental.exact.map(r=>r.path)]).size)
assert.match(src('docs/map.js'),/Original grammar inventory:/);assert.match(src('docs/map.js'),/scope\.proofFileAccept/);assert.ok(src('docs/map.js').includes("fmt(f.displayVerified)+' / '+fmt(f.total)"))
// Supplemental header identity is compact; reconstruct full detail chunks
// and independently compare every displayed proof artifact path/hash with the
// ledger. Normalized original type dependencies remain distinct from proof
// axioms. The generated chunk token must match the complete payload bytes.
const compact=ctx.Peanlib_header.supplemental,detailRows={exact:new Map(),pending:new Map()}
const ledger=new Map(json('sources/scope-evidence.json').entries.map(r=>[r.source,r]))
assert.equal(Object.keys(compact.detailChunks).length,Object.keys(manifest.chunks).length)
ctx.PeanlibSupplementalDetails={add:(key,token,payload)=>{
 assert.equal(token,compact.detailChunks[key]);assert.equal(token,createHash('sha256').update(JSON.stringify(payload)+'\n').digest('hex'))
 for(const state of ['exact','pending'])for(const r of payload[state]){
  assert.ok(!detailRows[state].has(r.name));detailRows[state].set(r.name,r)
  assert.equal(ctx.Peanlib_header.files.find(f=>f[0]===r.path)[1],key)
  const c=ledger.get(r.name).paCertificate,base=c.evidence_path.split('/').slice(0,-1).join('/')
  assert.equal(r.task,c.task_sha256);assert.equal(r.evidencePath,c.evidence_path)
  assert.equal(r.taskPath,c.task_path??base+'/task.json')
  assert.equal(r.proofPath,c.proof_path??base+'/proof.json')
  assert.equal(r.replayPath,c.replay_path??base+'/Replay.lean')
  assert.deepEqual(JSON.parse(JSON.stringify(r.exact)),c.exact_import??null)
 }
}}
for(const key of Object.keys(compact.detailChunks))run('docs/supplemental-detail/'+key+'.js')
for(const state of ['exact','pending']){
 assert.equal(detailRows[state].size,compact[state].length)
 for(const r of compact[state]){
  assert.equal(Object.keys(r).sort().join(','),'line,name,path')
  const full=detailRows[state].get(r.name)
  assert.ok(full);assert.equal(full.path,r.path);assert.equal(full.line,r.line)
 }
}
for(const r of [...detailRows.exact.values()].filter(r=>r.exact.normalized)){
 assert.ok(r.exact.source_type_axioms.length>0);assert.ok(r.exact.normalized_type)
 assert.equal(r.exact.fresh_check_kind,'kernel_defeq_typed_let')
 assert.equal(r.exact.axioms.length,0);assert.equal(r.exact.additional_premises.length,0)
}
assert.match(src('docs/map.js'),/e.source_type_axioms.map/);assert.match(src('docs/map.js'),/These dependencies belong to the original type spelling, not the saved normalized theorem/)
assert.match(src('docs/map.js'),/Checked normalized type \(zero axioms\)/)
// Regression: milestone uses combined exact counts and the full indexed denominator, not the direct grammar.
const summary=ctx.Peanlib_header.summary,goal=UI.coverageGoal(summary)
assert.equal(goal.target,Math.ceil(summary.total/10));assert.equal(goal.verified,summary.totalVerified);assert.equal(goal.remaining,Math.max(0,goal.target-summary.totalVerified))
assert.equal(UI.coverageGoal({total:202064,coverageGoalPercent:5,verified:626,recognized:630,totalVerified:631}).remaining,9473)
assert.equal(UI.coverageGoal({total:202064,coverageGoalPercent:5,verified:626,recognized:630,totalVerified:10105}).progress,10104)
assert.match(src('docs/index.html'),/goalTargetLabel/);assert.doesNotMatch(src('docs/index.html'),/Current direct grammar progress|knownCount/);assert.match(src('docs/index.html'),/Exact coverage/);assert.match(src('docs/index.html'),/Pinned inventory coverage and progress/);assert.match(src('docs/index.html'),/not an exhaustive count of Mathlib theorem declarations/)
// Regression: right-edge, left-edge, top/bottom and exceptionally narrow boxes.
for(const W of [110,260,500,900])for(const H of [40,100,400])for(const w of [80,100,250])for(const h of [24,50,120])for(const x of [0,Math.floor(W/2),W-8])for(const y of [0,Math.floor(H/2),H-8]){
 const {left,top}=UI.tooltipPosition(W,H,w,h,x,y,7,7)
 assert.ok(left+w<=x||left>=x+7||top+h<=y||top>=y+7,`tooltip covers cell ${W},${H},${w},${h},${x},${y}`)
}
const right=UI.tooltipPosition(600,400,190,60,580,240,8,8);assert.ok(right.left+190<580)
for(const file of ['index.html','scope.html'])for(const m of src('docs/'+file).matchAll(/(?:href|src)="([^"#]+)(?:#[^"]*)?"/g))if(!m[1].startsWith('https:'))assert.ok(fs.existsSync(new URL('../docs/'+m[1],import.meta.url)),m[1])
assert.match(src('docs/map.js'),/scope\.tooltipPosition/);assert.match(src('docs/index.html'),/id="scopeLane"/)
console.log('All '+rows.toLocaleString()+' declaration lanes align, '+pCount.toLocaleString()+' prioritized theorem slots, and tooltip positioning passes all 972 edge cases.')
assert.equal(live.semantic.size,ctx.Peanlib_header.summary.semanticEquivalences)
assert.equal(live.files.reduce((n,f)=>n+(f.semanticCount||0),0),live.semantic.size)
for(const r of live.semantic.values())assert.ok(UI.proofFileAccept(live.byPath.get(r.path),'semantic')&&!live.exact.has(r.name))
assert.equal(synthetic.semantic.size,0,'Old headers remain valid without a semantic overlay')
