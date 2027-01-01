// With Mathlib installed, exercise both public paths and the failure
// cases. Work entirely under .work. No comparison record is updated.
import assert from 'node:assert/strict'
import {mkdirSync,mkdtempSync,readFileSync,writeFileSync} from 'node:fs'
import {delimiter,join} from 'node:path'
import {here,run,sha} from '../tools/environment.mjs'
import {expectedLog} from '../tools/records.mjs'
import {checkout,environment} from '../survey/workspace.mjs'
import {revision} from '../survey/catalog.mjs'

const args=process.argv.slice(2)
assert.ok(args.every(a=>a==='--lean-path'))
const inherit=args.includes('--lean-path')
const base=environment(checkout(),inherit)
mkdirSync(here('.work'),{recursive:true})
const tmp=mkdtempSync(here('.work','conversion-'))
const dir=join(tmp,'View'),names=['Nat.odd_iff','Nat.prime_two','Nat.dist_comm','Nat.totient_two','Nat.multichoose_one_right']
const cli=(args,status=0)=>run(process.execPath,['peanlib.mjs',...args],{status})
const input=name=>readFileSync(join(dir,name),'utf8')
const env={...base,LEAN_PATH:[dir,base.LEAN_PATH].join(delimiter)}
const flags=inherit?['--mathlib','--lean-path']:['--mathlib']
const r=JSON.parse(cli(['module',dir,...flags,...names]))
assert.ok(r.ok&&r.kernel&&r.standalone&&r.importChecked)
assert.equal(r.theory,'pa')
assert.equal(r.mathlib.revision,revision)
assert.equal(r.mathlib.module,'AsMathlib')
assert.deepEqual(r.mathlib.axioms,[])
assert.equal(r.mathlib.importChecked,true)
assert.equal(r.mathlib.kernel,true)
assert.deepEqual(r.mathlib.exports.map(x=>x.name),names)
assert.deepEqual(r.mathlib.exports.map(x=>x.normalized),[true,true,false,true,true])
assert.deepEqual(r.mathlib.exports.map(x=>x.mathlibTypeAxioms),[
  ['propext'],['propext'],[],['Classical.choice','Quot.sound','propext'],['Quot.sound','propext']])
for(const item of r.mathlib.exports){
  assert.deepEqual(item.axioms,[])
  assert.deepEqual(item.premises,[])
}
assert.doesNotMatch(input('Peanlib.lean'),/^import Mathlib|^import AsMathlib/m)
const source=input('AsMathlib.lean'),check=input('CheckImport.lean')
assert.equal(sha(source),r.mathlib.sha256.source)
assert.equal(sha(check),r.mathlib.sha256.check)
assert.equal(run('lean',['examples/MathlibView.lean'],{env}),expectedLog(r.mathlib.exports.map(x=>x.exact)))
const pure={...process.env,LEAN_PATH:dir,LEAN_SRC_PATH:''}
assert.ok(run('lean',[join(dir,'Check.lean')],{env:pure}).includes('does not depend on any axioms'))

function reject(name,src,from,to,why){
  assert.ok(src.includes(from),from)
  const file=join(tmp,name+'.lean')
  writeFileSync(file,src.replace(from,to),{flag:'wx'})
  assert.match(run('lean',[file],{env,status:1}),why)
}
reject('DifferentSource',source,'(``Nat.prime_two,','(``Nat.odd_iff,',/kernel rejected type conversion/)
reject('RawType',source,'(Peanlib.MathlibView.prime 2) :=','(Nat.Prime 2) :=',/unexpected axioms in .*nat_prime_two.*propext/)
reject('Borrowed',source,'  Peanlib.Checked.nat_totient_two.original','  Nat.totient_two',/exact alias refers to original proof/)
reject('Bypass',source,'  Peanlib.Checked.nat_totient_two.original','  rfl',/missing PA-derived proof/)
reject('HideDependency',check,'#["propext"]','#[]',/unexpected original type dependencies/)
cli(['module',join(tmp,'NoSource'),...flags,'matrix_selector'],2)
cli(['module',join(tmp,'NoPin'),'--lean-path','nat_odd_iff'],2)
const payload={names:['Nat.prime_two'],mathlib:inherit?'lean-path':'lake'}
// The cold canonical-only API route must match the direct CLI's canonical
// audit, without scanning unrelated supplementary or semantic source records.
const response=JSON.parse(run(process.execPath,['--import',here('tests/fixtures/reject-unrelated-inventory.mjs'),'peanlib.mjs','call','peanlib_module',JSON.stringify(payload)]))
assert.ok(response.mathlib.kernel&&response.mathlib.importChecked)
assert.equal(response.mathlib.exports[0].exact,'Peanlib.AsMathlib.nat_prime_two')
assert.equal(sha(response.mathlib.source),response.mathlib.sha256.source)
assert.equal(sha(response.mathlib.check),response.mathlib.sha256.check)
console.log('Mathlib views, kernel conversions, independent re-import, MCP and tampering tests passed.')
