import assert from 'node:assert/strict'
import {spawnSync} from 'node:child_process'
import {here,sha} from '../tools/environment.mjs'

const guard=here('tests/fixtures/reject-unrelated-scope-ledger.mjs')
const call=(args)=>{
  const request={jsonrpc:'2.0',id:1,method:'tools/call',params:{name:'peanlib_module',arguments:args}}
  const r=spawnSync(process.execPath,['--import',guard,here('mcp/server.mjs')],{
    input:JSON.stringify(request)+'\n',encoding:'utf8',maxBuffer:16*1024*1024
  })
  assert.ifError(r.error)
  assert.equal(r.status,0,r.stderr)
  assert.equal(r.stderr,'')
  const reply=JSON.parse(r.stdout)
  assert.equal(reply.id,1)
  assert.ok(reply.result&&!reply.error)
  return {reply:reply.result,body:JSON.parse(reply.result.content[0].text)}
}
const task=['pa',['all',['imp',['le',['v',0],2],['lt',['v',0],3]]],'?']
const {reply,body}=call({linearTask:task})
assert.equal(reply.isError,false)
assert.ok(body.ok&&body.kernel&&body.standalone&&body.importChecked)
assert.deepEqual(body.axioms,[])
assert.equal(body.theory,'pa')
assert.equal(body.components.length,1)
const c=body.components[0]
assert.equal(c.mathlibName,undefined)
assert.deepEqual(c.arithmetic.premises,[])
assert.ok(c.declarations.includes('Peanlib.Checked.submission.arithmetic'))
assert.equal(sha(body.source),body.sha256.source)
assert.equal(sha(body.check),body.sha256.check)
const named=call({names:['Nat.dist_comm']})
assert.equal(named.reply.isError,false,named.reply.content[0].text.slice(0,1000))
assert.ok(named.body.ok&&named.body.kernel&&named.body.standalone&&named.body.importChecked)
assert.deepEqual(named.body.axioms,[])
assert.equal(named.body.theory,'pa')
assert.ok(named.body.components.some(c=>c.id==='nat_dist_comm'&&c.mathlibName==='Nat.dist_comm'))
assert.equal(sha(named.body.source),named.body.sha256.source)
assert.equal(sha(named.body.check),named.body.sha256.check)
console.log('Cold fresh and canonical named modules pass kernel and independent import without unrelated scope ledger')
