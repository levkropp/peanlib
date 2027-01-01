// Test-only tripwire. A supplementary source-certificate-only module already
// audits the selected source and freshly checks its PA proof. It must not
// additionally build the whole coverage inventory. Canonical-only named and
// Mathlib-view modules retain the audited canonical comparison route; hybrid
// supplementary source plus named modules still require the full inventory.
import fs from 'node:fs'
import {syncBuiltinESMExports} from 'node:module'
const original=fs.readFileSync
fs.readFileSync=function(path,...args){
  const name=String(path).replaceAll('\\','/')
  if((name.endsWith('/survey/Scan.lean')||name==='survey/Scan.lean')&&
      new Error().stack?.includes('at inventory (')){
    throw Error('source-only path regression: unrelated coverage inventory')
  }
  return original.call(this,path,...args)
}
syncBuiltinESMExports()
