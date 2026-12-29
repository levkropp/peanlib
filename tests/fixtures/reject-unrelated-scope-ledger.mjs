// Test-only tripwire for a fresh module containing only a new PA proof.
// A named Mathlib alias must still take the audited inventory route.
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
