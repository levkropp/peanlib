import assert from 'node:assert/strict'
import {resolve} from 'node:path'
import {root} from './environment.mjs'
import {readScopeSnapshot,migrateScopeLedger,exportScopeLedger,exportGitScopeLedger} from './scope-ledger-storage.mjs'
const [cmd,arg,...rest]=process.argv.slice(2)
if(cmd!=='export-git')assert.equal(rest.length,0,'Usage: scope-ledger.mjs inspect | migrate EXPECTED-PHYSICAL-SHA | export OUTPUT | export-git REPO REF OUTPUT')
let result
if(cmd==='inspect'){assert.equal(arg,undefined);const s=readScopeSnapshot(root);result={logicalSHA256:s.logicalSHA256,physicalSHA256:s.physicalSHA256,entryCount:s.ledger.entries.length,files:s.files}}
else if(cmd==='migrate'){assert.match(arg,/^[0-9a-f]{64}$/);const s=migrateScopeLedger(root,arg);result={logicalSHA256:s.logicalSHA256,physicalSHA256:s.physicalSHA256,entryCount:s.ledger.entries.length,files:s.files}}
else if(cmd==='export'){assert.ok(arg);result=exportScopeLedger(root,resolve(arg))}
else if(cmd==='export-git'){assert.ok(arg&&rest.length===2);result=exportGitScopeLedger(resolve(arg),rest[0],resolve(rest[1]))}
else throw Error('Usage: scope-ledger.mjs inspect | migrate EXPECTED-PHYSICAL-SHA | export OUTPUT')
console.log(JSON.stringify(result))
