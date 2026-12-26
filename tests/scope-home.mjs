import assert from 'node:assert/strict'
import fs from 'node:fs'
import vm from 'node:vm'
import {gzipSync} from 'node:zlib'
const src=n=>fs.readFileSync(new URL('../docs/'+n,import.meta.url),'utf8')
const html=src('index.html'),app=src('map.js')
function harness(useWarm){
 const requests=[]
 const makeNode=()=>({style:{},value:'',innerHTML:'',textContent:'',clientWidth:0,hidden:false,
  setAttribute(k,v){this[k]=v},add(){},querySelectorAll(){return []},addEventListener(){},scrollIntoView(){}})
 const nodes=new Map([...html.matchAll(/id="([^"]+)"/g)].map(m=>[m[1],makeNode()]))
 for(const id of ['declarations','dpager'])nodes.set(id,makeNode())
 const location={protocol:'https:',hash:''}
 let ctx
 const document={
  getElementById:id=>{assert.ok(nodes.has(id),'Missing DOM fixture node '+id);return nodes.get(id)},
  querySelectorAll(){return []},addEventListener(){},createElement(){return makeNode()},
  head:{appendChild(node){
   requests.push(node.src)
   queueMicrotask(()=>{try{vm.runInContext(src(node.src.split('?')[0]),ctx);node.onload()}catch(e){if(node.onerror)node.onerror();else throw e}})
  }}
 }
 const history={replaceState(_s,_t,hash){location.hash=hash},pushState(_s,_t,hash){location.hash=hash}}
 ctx=vm.createContext({document,URLSearchParams,location,history,Option:class{},ResizeObserver:class{observe(){}},addEventListener(){},window:{devicePixelRatio:1},innerWidth:1280,setTimeout,clearTimeout})
 for(const n of ['header.js','arithmetic.js','site.js','scope-map.js','scope-explorer.js'])vm.runInContext(src(n),ctx)
 if(!useWarm)delete ctx.Peanlib_header.home
 const instrumented=app.replace(/\}\)\(\)\s*$/,"globalThis.ScopeHomeTest={inspect,search,route,home,byPath,scopeOf};})()")
 assert.notEqual(instrumented,app)
 vm.runInContext(instrumented,ctx)
 return {ctx,nodes,requests,ui:ctx.ScopeHomeTest}
}
const warm=harness(true),cold=harness(false)
await warm.ui.inspect();await cold.ui.inspect()
const {nodes,ui,ctx,requests}=warm,s=ctx.Peanlib_header.summary
assert.ok(ctx.Peanlib_header.home,'Generated home shard missing')
assert.equal(nodes.get('detail').innerHTML,cold.nodes.get('detail').innerHTML,'Default inspector differs')
assert.equal(nodes.get('declarations').innerHTML,cold.nodes.get('declarations').innerHTML,'Default declaration list differs')
assert.match(nodes.get('detail').innerHTML,/Dist\.lean/)
assert.equal(requests.length,0,'Warm default unnecessarily fetched a directory')
assert.deepEqual([...cold.requests].sort(),['catalog/Data.js','scope-catalog/Data.js'])
// Direct navigation to a verified source uses the already hydrated exact links.
ui.route(ui.home,'Nat.dist_comm');await ui.inspect()
assert.match(nodes.get('detail').innerHTML,/Nat\.dist_comm/)
assert.match(nodes.get('detail').innerHTML,/replays\/nat_dist_comm\.lean/)
assert.equal(requests.length,0,'Warm proof inspection unnecessarily loaded full catalog')
// Full directory search must still fetch BOTH complete catalogs, and must
// invalidate the warm row's object-keyed declaration to research lane mapping.
nodes.get('area').value='Data';nodes.get('scopeLane').value='translated_arithmetic'
nodes.get('query').value='Nat.dist_comm';await ui.search();await ui.inspect()
assert.deepEqual([...requests].sort(),['catalog/Data.js','scope-catalog/Data.js'])
assert.match(nodes.get('detail').innerHTML,/Nat\.dist_comm/)
assert.match(nodes.get('detail').innerHTML,/Current arithmetic grammar/)
assert.match(nodes.get('detail').innerHTML,/replays\/nat_dist_comm\.lean/)
assert.ok(ui.home.scopeByDecl.has(ui.home.decls.find(r=>r[0]==='Nat.dist_comm')),'Full catalog did not invalidate warm row lookup')
// An unrestricted global declaration search still returns a non-Nat source.
nodes.get('area').value='';nodes.get('scopeLane').value='';nodes.get('query').value='RiemannHypothesis'
await ui.search();await ui.inspect()
assert.match(nodes.get('detail').innerHTML,/RiemannHypothesis/)
assert.equal(requests.length,2*Object.keys(ctx.Peanlib_header.grouped).length)
assert.equal(new Set(requests).size,requests.length,'Catalog chunk fetched twice')
// Verify independent proof status filters and unchanged coverage.
nodes.get('query').value='';nodes.get('state').value='verified';await ui.search();await ui.inspect()
const proofUI=ctx.PeanlibScopeUI,overlay=proofUI.proofOverlay(ctx.Peanlib_header,ctx.Peanlib_arithmetic.goals)
const count=()=>Number(nodes.get('resultCount').textContent.match(/^[\d,]+/)[0].replaceAll(',',''))
assert.equal(count(),overlay.files.filter(f=>proofUI.proofFileAccept(f,'verified')).length)
nodes.get('state').value='counterpart';await ui.search();await ui.inspect()
assert.equal(count(),overlay.files.filter(f=>proofUI.proofFileAccept(f,'counterpart')).length)
assert.equal(nodes.get('floor').textContent,s.globalFloorPercent)
assert.equal(nodes.get('goalMeter').value,Math.min(s.totalVerified,Math.ceil(s.total/10)))
const header=src('header.js'),headerWithout=structuredClone(ctx.Peanlib_header)
delete headerWithout.home
const oldHeader='globalThis.Peanlib_header='+JSON.stringify(headerWithout)+'\n'
const savedRaw=cold.requests.reduce((n,p)=>n+Buffer.byteLength(src(p)),0)-(Buffer.byteLength(header)-Buffer.byteLength(oldHeader))
const savedGzip=cold.requests.reduce((n,p)=>n+gzipSync(src(p)).length,0)-(gzipSync(header).length-gzipSync(oldHeader).length)
assert.ok(savedRaw>1e6&&savedGzip>100000,'Expected substantial warm initial transfer reduction')
console.log('Warm initial explorer, legacy fallback, exact links, full directory/global search, verified/awaiting-match filters and source lane cache verified. Initial transfer saved '+savedRaw+' raw bytes and '+savedGzip+' gzip-estimated bytes.')
const sem=harness(true)
assert.equal(sem.nodes.get('semanticCount').textContent,sem.ctx.Peanlib_header.semantic.length.toLocaleString('en-US'))
sem.nodes.get('state').value='semantic'
sem.nodes.get('query').value='Nat.ModEq.multisetSum_zero'
await sem.ui.search();await sem.ui.inspect()
assert.match(sem.nodes.get('detail').innerHTML,/Verified PA equivalence/)
assert.match(sem.nodes.get('detail').innerHTML,/Host axioms used by the equivalence/)
assert.match(sem.nodes.get('detail').innerHTML,/propext/)
assert.match(sem.nodes.get('detail').innerHTML,/multiset-semantic-lead\/Replay\.lean/)
assert.match(sem.nodes.get('detail').innerHTML,/does not add exact-port credit/)
assert.doesNotMatch(sem.nodes.get('detail').innerHTML,/This research lane is an encoding-review classification/)
console.log('Verified-equivalence filter and full source inspector show separate PA proof evidence and disclosed host axioms.')

// Regression: full verified PA equivalence is visible even when the exact
// original source type remains unmatched. Never convert semantic credit to exact.
const mixedNames=['Int.bitwise_or','Int.bitwise_and','Int.bitwise_diff','Int.bitwise_xor'];
for(const name of mixedNames){
 if(!sem.ctx.Peanlib_header.semantic.some(r=>r.name===name))continue;
 sem.nodes.get('state').value='semantic';sem.nodes.get('query').value=name;
 await sem.ui.search();await sem.ui.inspect();
 assert.match(sem.nodes.get('detail').innerHTML,/Verified PA equivalence/);
 assert.match(sem.nodes.get('detail').innerHTML,/Host axioms used by the equivalence/);
 assert.match(sem.nodes.get('detail').innerHTML,/Quot\.sound/);
 assert.match(sem.nodes.get('detail').innerHTML,/does not add exact-port credit/);
 assert.ok(!sem.ctx.Peanlib_header.supplemental.exact.some(r=>r.name===name));
}
