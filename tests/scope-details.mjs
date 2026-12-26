import assert from 'node:assert/strict'
import fs from 'node:fs'
import vm from 'node:vm'
import {gzipSync} from 'node:zlib'
const src=n=>fs.readFileSync(new URL('../docs/'+n,import.meta.url),'utf8')
const html=src('index.html'),app=src('map.js')
const compactHeader=vm.runInNewContext(src('header.js')),details={exact:new Map(),pending:new Map()}
const chunkContext=vm.createContext({PeanlibSupplementalDetails:{add(key,token,payload){
 assert.equal(token,compactHeader.supplemental.detailChunks[key])
 for(const state of ['exact','pending'])for(const r of payload[state])details[state].set(r.name,r)
}}})
for(const key of Object.keys(compactHeader.supplemental.detailChunks))vm.runInContext(src('supplemental-detail/'+key+'.js'),chunkContext)
const full={exact:compactHeader.supplemental.exact.map(r=>details.exact.get(r.name)),pending:compactHeader.supplemental.pending.map(r=>details.pending.get(r.name))}
assert.ok(full.exact.every(Boolean)&&full.pending.every(Boolean))
const normalized=full.exact.find(r=>r.exact.normalized&&r.exact.fresh_import_report_path&&r.path.startsWith('Order/'))??full.exact.find(r=>r.exact.normalized&&r.exact.fresh_import_report_path)??full.exact.find(r=>r.exact.normalized)
const direct=full.exact.find(r=>!r.exact.normalized&&r.path.startsWith('Data/'))
const pending=full.pending[0]
assert.ok(normalized&&direct,'Expected representative normalized and direct receipts')
const composed=full.exact.find(r=>r.name==='Nat.exists_prime_lt_and_le_two_mul')
assert.ok(composed?.composedProof?.componentCount===13,'Verified composed Bertrand metadata missing')
assert.ok(!direct.composedProof,'Ordinary proof mislabeled as composition')
const selected=[direct,normalized,composed,...(pending?[pending]:[])]
function harness({legacy=false,stale=false,offline=false,initialHash=''}={}){
 const requests=[],makeNode=()=>({style:{},value:'',innerHTML:'',textContent:'',clientWidth:0,hidden:false,
  setAttribute(k,v){this[k]=v},add(){},querySelectorAll(){return []},addEventListener(){},scrollIntoView(){this.jumps=(this.jumps??0)+1},focus(){this.focused=true}})
 const nodes=new Map([...html.matchAll(/id="([^"]+)"/g)].map(m=>[m[1],makeNode()]))
 for(const id of ['declarations','dpager'])nodes.set(id,makeNode())
 const location={protocol:offline?'file:':'https:',hash:initialHash}
 let ctx
 const document={getElementById:id=>{assert.ok(nodes.has(id),'Missing DOM fixture node '+id);return nodes.get(id)},
  querySelectorAll(){return []},addEventListener(){},createElement(){return makeNode()},
  head:{appendChild(node){
   requests.push(node.src)
   queueMicrotask(()=>{try{
    const path=node.src.split('?')[0];let code=src(path)
    if(stale&&path.startsWith('supplemental-detail/'))code=code.replace(/add\(("[^"]+"),"[a-f0-9]{64}"/,'add($1,"'+('0'.repeat(64))+'"')
    vm.runInContext(code,ctx);node.onload()
   }catch(e){if(node.onerror)node.onerror();else throw e}})
  }}}
 const history={replaceState(_s,_t,hash){location.hash=hash},pushState(_s,_t,hash){location.hash=hash}}
 ctx=vm.createContext({document,URLSearchParams,location,history,Option:class{},ResizeObserver:class{observe(){}},addEventListener(){},window:{devicePixelRatio:1},innerWidth:1280,setTimeout,clearTimeout})
 for(const n of ['header.js','arithmetic.js','site.js','scope-map.js','scope-explorer.js'])vm.runInContext(src(n),ctx)
 if(legacy)ctx.Peanlib_header.supplemental=structuredClone(full)
 const instrumented=app.replace(/\}\)\(\)\s*$/,"globalThis.ScopeDetailsTest={inspect,search,route,goToFile,home,byPath};})()")
 assert.notEqual(instrumented,app)
 vm.runInContext(instrumented,ctx)
 return {ctx,nodes,requests,ui:ctx.ScopeDetailsTest}
}
const detailRequests=h=>h.requests.filter(s=>s.startsWith('supplemental-detail/'))
async function inspect(h,r){
 h.ui.goToFile(h.ui.byPath.get(r.path),r.name);await h.ui.inspect()
 const rendered=h.nodes.get('detail').innerHTML
 for(const name of ['taskPath','proofPath','replayPath','evidencePath'])assert.ok(rendered.includes(r[name]),'Missing original '+name+' on '+r.name)
 if(r.exact){
  for(const name of ['comparison_path','fresh_import_path'])assert.ok(rendered.includes(r.exact[name]),'Missing original '+name+' on '+r.name)
  if(r.exact.fresh_import_report_path)assert.ok(rendered.includes(r.exact.fresh_import_report_path),'Missing recorded fresh audit report')
  assert.ok(rendered.includes('Supplementary exact'))
  assert.match(rendered,/This exact source theorem counts toward global verified coverage/)
  if(r.composedProof){assert.match(rendered,/Terminal-step replay/);assert.match(rendered,/Replay the full PA derivation/);assert.match(rendered,/guide.html#source-replay/);assert.match(rendered,/conditional final step/);assert.ok(rendered.includes(String(r.composedProof.componentCount)+' components'))}else{assert.doesNotMatch(rendered,/Terminal-step replay|Replay the full PA derivation/)}
  assert.doesNotMatch(rendered,/does not grant PA proof credit|not PA proof credit|Proposed encoding:/)
  if(r.exact.normalized){
   assert.match(rendered,/Dependencies of the original Mathlib type/)
   for(const ax of r.exact.source_type_axioms)assert.ok(rendered.includes('<code>'+ax+'</code>'))
   assert.match(rendered,/Checked normalized type \(zero axioms\)/)
   assert.match(rendered,/typed assignment at the unmodified source type/)
   assert.doesNotMatch(rendered,/axiom-free exact source import/)
  }else assert.match(rendered,/axiom-free exact source import/)
 }else{
  assert.match(rendered,/Awaiting match/);assert.match(rendered,/receives no exact coverage credit/)
  if(h.ctx.Peanlib_header.semantic.some(x=>x.name===r.name)){
   assert.match(rendered,/Verified PA formulation/)
   assert.match(rendered,/Host axioms used by the equivalence/)
   assert.match(rendered,/Original PA proof/)
  }else assert.match(rendered,/PA derivation is verified, but this source slot earns no exact coverage credit/)
  assert.doesNotMatch(rendered,/Counted in global verified coverage/)
 }
 return rendered
}
const live=harness();await live.ui.inspect()
const {ctx,nodes,ui,requests}=live,s=ctx.Peanlib_header.summary
assert.match(nodes.get('detail').innerHTML,/Dist\.lean/)
assert.equal(requests.length,0,'Initial warm dashboard must not fetch catalogs or supplemental detail')
ui.route(ui.home,'Nat.dist_comm');await ui.inspect()
assert.match(nodes.get('detail').innerHTML,/replays\/nat_dist_comm.lean/)
assert.match(nodes.get('detail').innerHTML,/This exact source theorem counts toward global verified coverage/)
assert.doesNotMatch(nodes.get('detail').innerHTML,/does not grant PA proof credit|not PA proof credit|Proposed encoding:/)
assert.equal(detailRequests(live).length,0,'Canonical source should not fetch supplemental detail')
// All-scope substring/declaration search still loads original catalogs but
// does not request any proof details for unrelated definitions.
nodes.get('query').value='RiemannHypothesis';await ui.search();await ui.inspect()
assert.match(nodes.get('detail').innerHTML,/RiemannHypothesis/)
assert.match(nodes.get('detail').innerHTML,/encoding-review classification; it does not grant PA proof credit/)
assert.doesNotMatch(nodes.get('detail').innerHTML,/This exact source theorem counts toward global verified coverage/)
assert.equal(detailRequests(live).length,0)
assert.equal(requests.length,2*Object.keys(ctx.Peanlib_header.grouped).length)
// Apply existing status filters before any detail retrieval.
nodes.get('query').value='';nodes.get('state').value='verified';await ui.search();await ui.inspect()
const overlay=ctx.PeanlibScopeUI.proofOverlay(ctx.Peanlib_header,ctx.Peanlib_arithmetic.goals)
const count=()=>Number(nodes.get('resultCount').textContent.match(/^[\d,]+/)[0].replaceAll(',',''))
assert.equal(count(),overlay.files.filter(f=>ctx.PeanlibScopeUI.proofFileAccept(f,'verified')).length)
nodes.get('state').value='counterpart';await ui.search();await ui.inspect()
assert.equal(count(),overlay.files.filter(f=>ctx.PeanlibScopeUI.proofFileAccept(f,'counterpart')).length)
assert.equal(detailRequests(live).length,0)
const group=r=>ui.byPath.get(r.path).key,keySet=new Set()
for(const r of selected){
 await inspect(live,r);keySet.add(group(r));assert.equal(detailRequests(live).length,keySet.size)
}
assert.equal(nodes.get('floor').textContent,s.globalFloorPercent)
assert.equal(nodes.get('goalMeter').value,Math.min(s.totalVerified,Math.ceil(s.total*(s.coverageGoalPercent??10)/100)))
assert.equal(nodes.has('paOnly'),false,'Homepage no longer renders the superseded coverage disclosure')
assert.ok(Number.isSafeInteger(s.totalAwaitingMatch)&&s.totalAwaitingMatch>=0,'Awaiting-match count remains part of the generated source data')
assert.ok(detailRequests(live).every(p=>p.includes('?v=')),'HTTPS chunks require matching version tokens')
// Full legacy header still renders byte-for-byte identical detail HTML with
// no detail chunk downloads; an offline file URL uses local proof links.
const legacy=harness({legacy:true}),offline=harness({offline:true})
for(const r of selected){
 const liveHtml=await inspect(live,r),legacyHtml=await inspect(legacy,r)
 assert.equal(liveHtml,legacyHtml,'Legacy full header rendering differs for '+r.name)
}
assert.equal(detailRequests(legacy).length,0)
await inspect(offline,direct)
assert.ok(detailRequests(offline).every(p=>!p.includes('?')),'Offline chunk URL must remain a plain local path')
assert.ok(offline.nodes.get('detail').innerHTML.includes('../'+direct.proofPath))
// A stale independently cached detail payload is rejected, never displayed
// as an exact evidence link or allowed to alter the coverage overlay.
const stale=harness({stale:true});stale.ui.goToFile(stale.ui.byPath.get(direct.path),direct.name)
await assert.rejects(()=>stale.ui.inspect(),/Could not load matching supplementary evidence/)
assert.ok(!stale.nodes.get('detail').innerHTML.includes(direct.proofPath))
assert.equal(stale.nodes.get('floor').textContent,s.globalFloorPercent)
// Compare the exact same header's previous full-record representation.
const oldHeader='globalThis.Peanlib_header='+JSON.stringify({...compactHeader,supplemental:full})+'\n',newHeader=src('header.js')
const raw=Buffer.byteLength(oldHeader)-Buffer.byteLength(newHeader),gz=gzipSync(oldHeader).length-gzipSync(newHeader).length
assert.ok(raw>100000&&gz>10000)
console.log('Compact supplemental overlay: '+raw+' raw header bytes and '+gz+' gzip-estimated initial bytes saved. Verified lazy detail links, normalized and pending inspectors, default/global search, filters, legacy/offline fallback and stale-token rejection.')

// An incoming theorem link must reveal the details below the full-width map, without moving ordinary or invalid links.
const deepHash='#'+new URLSearchParams({file:composed.path,name:composed.name})
for(const [initialHash,jump] of [[deepHash,1],['',0],['#method',0],['#exploreTitle',0],['#'+new URLSearchParams({file:composed.path,name:'NoSuchTheorem'}),0]]){
 const h=harness({initialHash});await new Promise(r=>setTimeout(r,0));const detail=h.nodes.get('detail')
 assert.equal(detail.jumps??0,jump,'Unexpected deep-link scroll for '+initialHash)
 if(jump){assert.ok(detail.focused);assert.ok(detail.innerHTML.includes(composed.name))}
}
