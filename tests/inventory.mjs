import assert from 'node:assert/strict'
import {readdirSync} from 'node:fs'
import {here,json,read,sha,line,pin,run} from '../tools/environment.mjs'
import {paths,receipt,inventory as proofIds} from '../tools/records.mjs'
import {inventory,classify,floorPercent,pages,status,lookup} from '../tools/progress.mjs'
import {translation} from '../survey/translate.mjs'
import {parse,pinTask,pinDraft} from '../tools/validate.mjs'
import {entry} from '../tools/sequence.mjs'
import {lower} from '../tools/calculus.mjs'
import {formula} from '../tools/library.mjs'
import {checkTargets} from '../survey/targets.mjs'
import {prepare} from '../survey/compare.mjs'
import {partition} from '../survey/batch.mjs'

const original=json('sources/foundation.json')
assert.equal(original.checker,pin)
assert.equal(original.tasks.length,34)
const ids=proofIds()
for(const {id,task,proof} of original.tasks){
  assert.equal(sha(read(paths(id).task)),task)
  assert.equal(sha(read(paths(id).proof)),proof)
}
for(const id of original.support)assert.ok(ids.includes(id))
const data=inventory(),{summary:s,files,all,compared}=data
assert.equal(s.files,8311)
assert.equal(s.theorems,202058+data.catalog.version.admitted)
assert.equal(data.catalog.version.historicalDenominator,202064)
assert.equal(s.catalogVersion,data.catalog.version.version)
assert.equal(s.catalogAddedSlots,data.catalog.version.admitted)
assert.equal(s.total,s.theorems+s.unresolved)
assert.equal(s.verified+s.open+s.nat+s.outside+s.unresolved,s.total)
assert.equal(s.recognized,s.verified+s.open)
assert.equal(s.verified,compared.size)
assert.equal(s.open,s.paOnly+s.awaitingProof)
assert.equal(s.paOnly,data.translated.size)
assert.ok(s.normalized>=106)
assert.equal(s.normalized,[...compared.values()].filter(x=>x.normalized).length)
assert.equal(s.typeDependencies,[...data.typeAxioms.values()].filter(a=>a.length).length)
assert.deepEqual(lookup(data,'Nat.odd_iff').mathlibTypeAxioms,['propext'])
assert.deepEqual(lookup(data,'Nat.prime_two').mathlibTypeAxioms,['propext'])
assert.deepEqual(lookup(data,'Nat.totient_zero').mathlibTypeAxioms,['Classical.choice','Quot.sound','propext'])
assert.deepEqual(lookup(data,'Nat.dist_comm').mathlibTypeAxioms,[])
const odd=lookup(data,'Nat.odd_iff')
assert.equal(odd.state,'verified')
assert.equal(odd.id,'nat_odd_iff')
assert.equal(odd.exact.name,'Peanlib.AsMathlib.nat_odd_iff')
assert.equal(odd.exact.normalized,true)
assert.deepEqual(odd.exact.axioms,[])
assert.ok(odd.exact.view.includes('oddNat'))
const normalized=prepare(all,['Nat.odd_iff','Nat.prime_two'])
assert.ok(normalized.exact.includes('Kernel.isDefEq'))
assert.ok(normalized.exact.includes('Kernel.check'))
assert.ok(normalized.exact.includes('Peanlib.MathlibView.primeIff'))
assert.ok(normalized.recheck.includes('collectAxioms aliasName'))
assert.equal(lookup(data,'Nat.dist_comm').exact.normalized,false)
const phi=lookup(data,'Nat.totient_gcd_mul_totient_mul')
assert.equal(phi.state,'verified')
assert.equal(phi.exact.normalized,true)
assert.match(phi.exact.view,/phiNat/)
assert.deepEqual(phi.needs,['totient_total'])
assert.deepEqual(phi.exact.axioms,[])
assert.deepEqual(phi.exact.premises,[])
const selections=lookup(data,'Nat.multichoose_one_right')
assert.equal(selections.state,'verified')
assert.deepEqual(selections.needs,['factorial_total'])
assert.equal(selections.exact.normalized,true)
assert.match(selections.exact.view,/multiNat/)
assert.deepEqual(selections.mathlibTypeAxioms,['Quot.sound','propext'])
assert.deepEqual(selections.exact.axioms,[])
assert.deepEqual(selections.exact.premises,[])
for(const n of ['Nat.succ_dvd_centralBinom','Nat.ascFactorial_mul_ascFactorial',
    'Nat.descFactorial_mul_descFactorial','Mathlib.Meta.NormNum.asc_factorial_aux']){
  const t=lookup(data,n)
  assert.equal(t.state,'verified')
  assert.deepEqual(t.exact.axioms,[])
  assert.deepEqual(t.exact.premises,[])
}
assert.ok(normalized.exact.includes('unless refs.contains proof'))
assert.ok(normalized.exact.includes('if refs.contains source'))
assert.deepEqual(lookup(data,'Nat.exists_infinite_primes').needs,['factorial_total','least_prime_le_factorial_succ'])
for(const name of ['Nat.prime_def_le_sqrt','Nat.exists_prime_and_dvd','Nat.Prime.dvd_choose','Nat.exists_infinite_primes']){
  const t=lookup(data,name)
  assert.equal(t.state,'verified')
  assert.deepEqual(t.mathlibTypeAxioms,['propext'])
  assert.equal(t.exact.normalized,true)
  assert.deepEqual(t.exact.axioms,[])
  assert.deepEqual(t.exact.premises,[])
}
for(const [name,id] of data.translated){
  const target=lookup(data,name)
  assert.equal(target.counterpart.id,id)
  assert.equal(target.counterpart.exactType,false)
  assert.equal(target.id,undefined)
  assert.equal(target.counterpart.taskSHA256,receipt(id).sha256.task)
  assert.ok(!compared.has(name))
}
assert.equal(classify({verified:0,paOnly:2,recognized:2,total:2}),'counterpart')
assert.equal(status(data).exactPAProvableDenominator,null)
assert.ok(s.recognized>=474)
const dist=files.find(f=>f.path==='Data/Nat/Dist')
assert.deepEqual([dist.total,dist.verified,dist.others,dist.state],[21,21,1,'matched'])
const roots=files.find(f=>f.path==='Data/Nat/Sqrt')
assert.deepEqual([roots.total,roots.verified,roots.state],[34,34,'matched'])
assert.ok(s.verified>=55)
assert.ok(files.some(f=>f.path.startsWith('Analysis/')&&f.state==='outside'))
assert.ok(files.some(f=>f.nat>0))
assert.equal(classify({verified:1,recognized:2,total:3}),'partial')
assert.equal(classify({verified:0,recognized:0,total:0}),'other')
assert.equal(classify({verified:0,recognized:4,total:5}),'ready')
assert.equal(classify({verified:1,recognized:1,total:2}),'partial')
assert.equal(classify({verified:0,recognized:0,total:2,nat:1}),'nat')
assert.equal(classify({verified:0,recognized:0,total:2,outside:2}),'outside')
assert.equal(floorPercent(2,3),'66.66666')
assert.equal(floorPercent(1,1),'100.00000')
assert.throws(()=>floorPercent(1,0))
assert.equal(lookup(data,'Nat.dist.triangle_inequality').state,'verified')
assert.equal(lookup(data,'RiemannHypothesis'),null)
assert.deepEqual(lookup(data,'Nat.factorial_zero').needs,['factorial_total'])
assert.deepEqual(lookup(data,'Nat.fib_gcd').needs,['fib_total'])
assert.deepEqual(lookup(data,'Nat.choose_le_middle').needs,['factorial_total'])
for(const id of ['fib_total','fib_unique','choose_total','choose_unique','choose_pascal']){
  assert.ok(ids.includes(id),id)
  assert.equal(receipt(id).theory,'pa')
}
assert.deepEqual(lookup(data,'Nat.dist_comm').needs,[])
const support=json('sources/comparisons.json').support
const used=new Set([...compared.values()].flatMap(r=>r.needs??[]))
assert.deepEqual(new Set(support.map(r=>r.id)),used)
for(const row of support){
  const hashes=receipt(row.id).sha256
  assert.equal(hashes.task,row.task)
  assert.equal(hashes.replay,row.replay)
  assert.ok(![...compared.values()].some(r=>r.id===row.id))
}
for(const [name,t] of all){
  pinTask(t.task)
  assert.equal(t.sha256,sha(line(t.task)))
  if(compared.has(name)){
    const match=compared.get(name)
    assert.equal(receipt(match.id).sha256.task,t.sha256)
    assert.deepEqual(match.axioms,[])
    assert.deepEqual(match.premises,[])
    assert.equal(match.from,'exportedNegative')
  }
}
const selected=prepare(all,['Nat.factorial_zero','nat_factorial_one'])
assert.equal(selected.rows.length,2)
const split=selected.plan
assert.equal(split.parts.length,2)
assert.deepEqual(split.parts.flatMap(p=>p.group.map(r=>r.id)),selected.rows.map(r=>r.id))
assert.deepEqual(split.modules,prepare(all,['nat_factorial_one','Nat.factorial_zero']).plan.modules)
assert.deepEqual(split.shared.group.map(r=>r.id),['factorial_total'])
assert.equal(split.combined.source,split.parts.map(p=>'import '+p.name+'\n').join(''))
assert.throws(()=>partition(selected.pure+'tamper',selected.rows,selected.support))
assert.deepEqual(selected.support.map(x=>x.id),['factorial_total'])
assert.match(selected.pure,/namespace Peanlib\.Checked\.factorial_total/)
assert.doesNotMatch(selected.exact,/Nat\.dist_comm/)
assert.throws(()=>prepare(all,['Nat.dist_comm','nat_dist_comm']))
assert.throws(()=>prepare(all,['not_mapped']))
const before=sha(read('sources/comparisons.json'))
for(const args of [['--only'],['--only','--generate'],['--only','Nat.dist_comm','--write']]){
  run(process.execPath,['survey/compare.mjs',...args],{status:1})
}
assert.equal(sha(read('sources/comparisons.json')),before)
const drift=new Map(all)
drift.delete('Nat.dist_comm')
assert.throws(()=>checkTargets(drift))
const x=['v',0],y=['v',1],bad=v=>assert.throws(()=>translation(v))
bad(['all',['=',y,x]])
bad(['=',['unsupported'],['num','1']])
bad(['=',['num','01'],['num','0']])
bad(['in',x,0])
const large=translation(['=',...Array(2).fill(['num','9007199254740993'])])
assert.ok(!JSON.stringify(large.task).includes('900719925474099'))
assert.deepEqual(translation(['all',['all',['=',x,y]]]).task,['pa',['all',['all',['=',x,y]]],'?'])
assert.equal(translation(['not',['=',['dist',['num','2'],['num','1']],['num','3']]]).task[1][0],'not')
assert.deepEqual(formula('entry',[1,2,3,4]).formula,lower(entry(1,2,3,4)))
assert.ok(!formula('sub',[x,0,x]).closed)
for(const n of ['1.0000000000000001','-0','-3','0.0','0e0','9007199254740992'])assert.throws(()=>parse('['+n+']'))
const task=['pa',['=',1,1],'?']
for(const bad of [['aca0',task[1],'rfl'],['pa',['=',2,2],'rfl'],['pa',task[1],{}],['pa',task[1],'rfl','?']])
  assert.throws(()=>pinDraft(task,bad))
const {header,library,arithmetic}=pages()
assert.equal(header.lemmas,ids.length)
assert.equal(library.names.filter(x=>x[6]).length,s.paOnly)
assert.ok(library.names.filter(x=>x[7]).length>=362)
assert.equal(arithmetic.goals.filter(x=>x[9]).length,s.paOnly)
assert.equal(arithmetic.goals.filter(x=>x[10].length).length,s.typeDependencies)
assert.equal(header.lemmas,library.names.length)
assert.equal(arithmetic.goals.length,all.size)
assert.equal(header.summary.verified,library.names.filter(x=>x[3]).length)
assert.equal(header.explicit,ids.filter(id=>receipt(id).ordinaryExportPremise).length)
assert.deepEqual(readdirSync(here('docs/catalog')).sort(),Object.keys(data.catalog.manifest.chunks).map(k=>k+'.js').sort())
for(const file of ['docs/index.html','docs/library.html','docs/mcp.html','docs/guide.html']){
  const src=read(file)
  for(const [,path] of src.matchAll(/(?:href|src)="([^"]+)"/g)){
    if(path.startsWith('https:')||path.startsWith('#'))continue
    const [page,anchor]=path.split('#')
    const target=read('docs/'+page)
    if(page==='library.html'&&anchor){
      // The library router resolves lemma and predicate IDs from its catalog.
      const names=[...library.names.map(([id])=>id),...library.definitions.map(d=>'predicate/'+d.name)]
      assert.ok(names.includes(anchor),path)
    }else if(anchor)assert.ok(target.includes('id="'+anchor+'"'),path)
  }
}
console.log('Checked',ids.length,'independent PA records,',all.size,'global arithmetic targets, provenance, bounds and offline assets.')
