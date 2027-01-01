// Test-only tripwire for fresh PA and canonical named modules.
// Canonical names must take the audited canonical inventory route without the scope ledger.
// Hybrid source-certificate plus named audit is covered by module-source-reuse.mjs.
import fs from 'node:fs'
import {syncBuiltinESMExports} from 'node:module'
const original=fs.readFileSync
fs.readFileSync=function(path,...args){
  const name=String(path).replaceAll('\\','/')
  if(name.endsWith('/sources/scope-evidence.json')||name==='sources/scope-evidence.json')
    throw Error('cold-path regression: unrelated scope ledger access')
  return original.call(this,path,...args)
}
syncBuiltinESMExports()
