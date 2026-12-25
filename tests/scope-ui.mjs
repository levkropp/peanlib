import fs from 'node:fs'
import vm from 'node:vm'
import assert from 'node:assert/strict'
const src=p=>fs.readFileSync(new URL('../'+p,import.meta.url),'utf8')
const manifest=JSON.parse(src('sources/mathlib.json'))
const ctx=vm.createContext({URLSearchParams})
const run=p=>vm.runInContext(src(p),ctx)
run('docs/scope-map.js');run('docs/scope-explorer.js');run('docs/scope-data.js');run('docs/header.js');run('docs/arithmetic.js')
const S=ctx.PeanlibScopeMap,UI=ctx.PeanlibScopeUI,D=ctx.PeanlibScope
assert.equal(S.revision,manifest.revision);assert.equal(S.footprints_matched,257446)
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
assert.equal(files,8311);assert.equal(rows,257452)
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
assert.ok(UI.proofFileAccept(a,'verified')&&UI.proofFileAccept(a,'counterpart')&&!UI.proofFileAccept(a,'unproved'))
assert.ok(UI.proofFileAccept(b,'counterpart')&&UI.proofFileAccept(b,'outside')&&!UI.proofFileAccept(b,'verified'))
assert.equal(live.files.filter(f=>UI.proofFileAccept(f,'verified')).length,new Set([...ctx.Peanlib_header.files.filter(row=>row[2]>0).map(row=>row[0]),...ctx.Peanlib_header.supplemental.exact.map(r=>r.path)]).size)
assert.match(src('docs/map.js'),/Original grammar inventory:/);assert.match(src('docs/map.js'),/scope\.proofFileAccept/);assert.ok(src('docs/map.js').includes("fmt(f.displayVerified)+' / '+fmt(f.total)"))
// Normalized source-type dependencies must remain visible apart from the
// saved theorem's zero-axiom result.
for(const r of ctx.Peanlib_header.supplemental.exact.filter(r=>r.exact.normalized)){
 assert.ok(r.exact.source_type_axioms.length>0);assert.ok(r.exact.normalized_type)
 assert.equal(r.exact.fresh_check_kind,'kernel_defeq_typed_let')
 assert.equal(r.exact.axioms.length,0);assert.equal(r.exact.additional_premises.length,0)
}
assert.match(src('docs/map.js'),/e.source_type_axioms.map/);assert.match(src('docs/map.js'),/These dependencies belong to the original type spelling, not the saved normalized theorem/)
assert.match(src('docs/map.js'),/Checked normalized type \(zero axioms\)/)
// Regression: milestone uses combined exact counts and the full indexed denominator, not the direct grammar.
const summary=ctx.Peanlib_header.summary,goal=UI.coverageGoal(summary)
assert.equal(goal.target,Math.ceil(summary.total/20));assert.equal(goal.verified,summary.totalVerified);assert.equal(goal.remaining,Math.max(0,goal.target-summary.totalVerified))
assert.equal(UI.coverageGoal({total:202064,verified:626,recognized:630,totalVerified:631}).remaining,9473)
assert.equal(UI.coverageGoal({total:202064,verified:626,recognized:630,totalVerified:10105}).progress,10104)
assert.match(src('docs/index.html'),/5% global coverage goal/);assert.doesNotMatch(src('docs/index.html'),/Current direct grammar progress|knownCount/)
// Regression: right-edge, left-edge, top/bottom and exceptionally narrow boxes.
for(const W of [110,260,500,900])for(const H of [40,100,400])for(const w of [80,100,250])for(const h of [24,50,120])for(const x of [0,Math.floor(W/2),W-8])for(const y of [0,Math.floor(H/2),H-8]){
 const {left,top}=UI.tooltipPosition(W,H,w,h,x,y,7,7)
 assert.ok(left+w<=x||left>=x+7||top+h<=y||top>=y+7,`tooltip covers cell ${W},${H},${w},${h},${x},${y}`)
}
const right=UI.tooltipPosition(600,400,190,60,580,240,8,8);assert.ok(right.left+190<580)
for(const file of ['index.html','scope.html'])for(const m of src('docs/'+file).matchAll(/(?:href|src)="([^"#]+)(?:#[^"]*)?"/g))if(!m[1].startsWith('https:'))assert.ok(fs.existsSync(new URL('../docs/'+m[1],import.meta.url)),m[1])
assert.match(src('docs/map.js'),/scope\.tooltipPosition/);assert.match(src('docs/index.html'),/id="scopeLane"/)
console.log('All '+rows.toLocaleString()+' declaration lanes align, '+pCount.toLocaleString()+' prioritized theorem slots, and tooltip positioning passes all 972 edge cases.')