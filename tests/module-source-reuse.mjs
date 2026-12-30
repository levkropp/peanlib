import assert from 'node:assert/strict'
import {spawnSync} from 'node:child_process'
import {here,sha} from '../tools/environment.mjs'
import {selectRows} from '../tools/module.mjs'

// Exercise the complete successful source-certificate-only module route,
// distinct from the recorded evidence lookup and the forbidden Mathlib alias.
const request={jsonrpc:'2.0',id:1,method:'tools/call',params:{name:'peanlib_module',arguments:{sourceName:'Nat.div2_val'}}}
const guard=here('tests/fixtures/reject-unrelated-inventory.mjs')
const r=spawnSync(process.execPath,['--import',guard,here('mcp/server.mjs')],{
  input:JSON.stringify(request)+'\n',encoding:'utf8',maxBuffer:64*1024*1024
})
assert.ifError(r.error)
assert.equal(r.status,0,r.stderr)
assert.equal(r.stderr,'')
const reply=JSON.parse(r.stdout)
assert.equal(reply.id,1)
assert.equal(reply.result.isError,false,reply.result.content[0].text.slice(0,1000))
const body=JSON.parse(reply.result.content[0].text)
assert.ok(body.ok&&body.kernel&&body.standalone&&body.importChecked)
assert.deepEqual(body.axioms,[])
assert.equal(body.theory,'pa')
assert.equal(body.mathlib,undefined)
assert.equal(body.sourceCertificate.name,'Nat.div2_val')
assert.equal(body.sourceCertificate.newKernelCheck,true)
assert.equal(body.sourceCertificate.exactHostIncluded,false)
const c=body.components.find(c=>c.id==='submission')
assert.ok(c)
for(const k of ['task','proof','replay'])assert.equal(c[k],body.sourceCertificate.receipt.sha256[k])
assert.equal(sha(body.source),body.sha256.source)
assert.equal(sha(body.check),body.sha256.check)
// An explicit additional named lemma still needs the ordinary full audit.
// This negative control must fail closed at the inventory guard, rather
// than bypassing the requested comparison lookup.
const namedRequest={...request,params:{...request.params,arguments:{...request.params.arguments,names:['Nat.dist_comm']}}}
const nr=spawnSync(process.execPath,['--import',guard,here('mcp/server.mjs')],{
  input:JSON.stringify(namedRequest)+'\n',encoding:'utf8',maxBuffer:64*1024*1024
})
assert.ifError(nr.error)
assert.equal(nr.status,0,nr.stderr)
assert.equal(nr.stderr,'')
const namedReply=JSON.parse(nr.stdout)
assert.equal(namedReply.result.isError,true)
const namedBody=JSON.parse(namedReply.result.content[0].text)
assert.ok(!namedBody.ok&&!namedBody.kernel)
assert.match(namedBody.error,/source-only path regression: unrelated coverage inventory/)
// The public helper retains its original default for a named selection.
const selected=selectRows(['Nat.dist_comm'])
assert.ok(selected.some(row=>row.id==='nat_dist_comm'&&row.name==='Nat.dist_comm'))
console.log('Source-certificate module: fresh PA replay and independent import retain exact recorded proof identity without a false Mathlib alias')
