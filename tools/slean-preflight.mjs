// Development-only Slean preflight. No evidence/ledger writes and no stock proof credit.
import assert from 'node:assert/strict'
import {createHash} from 'node:crypto'
import {spawnSync} from 'node:child_process'
import {existsSync,mkdirSync,mkdtempSync,readFileSync,realpathSync,writeFileSync} from 'node:fs'
import {resolve,relative,isAbsolute,join} from 'node:path'
import {performance} from 'node:perf_hooks'
import {here,root,assertFastPeanis,fastCLI,combinedPin,artifactStorage,readArtifactBytes} from './environment.mjs'

const scriptBegin=performance.now()
const digest=x=>createHash('sha256').update(x).digest('hex')
const expected={
  win32:'b78976514f1ae6dd8627984b537255c6e075d2d5c5162ab028bc5be54f7f42f2',
  linux:'dfb05cdb07435ad14c90c1a7d12299f236deadb6c0e59abd1097ce45e9d8298c'
}
const stamp='slean 1.16.0'
const official=expected[process.platform]
assert.ok(official,'Development preflight is pinned to Windows/Linux x86-64')
const configured=process.env.PEANLIB_SLEAN_DEV_LEAN||
  (process.platform==='win32'?here('.work','slean-development-v1.16.0','slean-4.33.1-slean.1.16.0-windows','bin','lean.exe'):'')
assert.ok(configured&&existsSync(configured),'Set PEANLIB_SLEAN_DEV_LEAN to the checksum-pinned isolated Slean executable.')
const lean=realpathSync(configured)
assert.equal(digest(readFileSync(lean)),official,'Unexpected Slean executable hash')
const env={...process.env,LEAN_PATH:'',LEAN_SRC_PATH:'',SLEAN_CDN:'0'}
const base=here('.work')
mkdirSync(base,{recursive:true})
const dir=mkdtempSync(join(base,'slean-preflight-'))
const call=(args,cwd=dir)=>spawnSync(lean,args,{cwd,env,encoding:'utf8',windowsHide:true,timeout:1800000,maxBuffer:128<<20})
const version=call(['--version']),driver=call(['--slean-version'])
assert.equal(version.status,0);assert.equal(driver.status,0)
assert.match(version.stdout,/Lean \(version 4\.33\.1,/u)
assert.equal(driver.stdout.trim(),stamp)
const realRoot=realpathSync(root)
function localPath(p,ext){
  const absolute=realpathSync(resolve(root,p)),rel=relative(realRoot,absolute)
  assert.ok(rel&&!isAbsolute(rel)&&rel!=='..'&&!rel.startsWith('..'+(process.platform==='win32'?'\\':'/')),'Input must be under this checkout')
  assert.ok(absolute.endsWith(ext),'Unexpected input extension')
  return absolute
}
const args=process.argv.slice(2)
let source,inputs={}
if(args.length===2&&args[0]==='--replay'){
  const p=localPath(args[1],'.lean');source=readFileSync(p,'utf8');inputs={replay:digest(readFileSync(p))}
}else if(args.length===3&&args[0]==='--candidate'){
  const t=localPath(args[1],'.json'),logical=relative(realRoot,resolve(root,args[2])).replaceAll('\\','/')
  const entry=artifactStorage.entry(logical)
  const p=entry?join(dir,'proof.json'):localPath(args[2],'.json')
  const task=readFileSync(t),proof=entry?readArtifactBytes(logical,artifactStorage.recordedProofSHA(logical)):readFileSync(p)
  if(entry)writeFileSync(p,proof,{flag:'wx',mode:0o600})
  assert.equal(JSON.parse(task)[0],'pa','Only PA candidate tasks are supported')
  assertFastPeanis(combinedPin)
  // The pinned Peanis emitter produces a candidate source; no kernel acceptance is claimed.
  source=fastCLI(['emit-checked',p,t],0,combinedPin)
  inputs={task:digest(task),proof:digest(proof),emitter:combinedPin,artifactStorage,readArtifactBytes}
}else throw Error('Usage: node tools/slean-preflight.mjs --candidate TASK.json PROOF.json | --replay Replay.lean')
assert.match(source,/\nend Replay\s*$/u)
assert.doesNotMatch(source,/\b(?:sorry|admit|native_decide|Classical\.choice)\b|^\s*axiom\s/mu)
const imports=source.match(/^import .+$/gm)||[]
assert.ok(imports.length>0&&imports.every(x=>['import Lean.Elab.Command','import Lean.Util.CollectAxioms','import Std.Data.HashMap'].includes(x.trim())),'Only standalone PA replay inputs are allowed')
const file=join(dir,'Replay.lean')
writeFileSync(file,source,{flag:'wx'})
const begin=performance.now()
const result=call(['-M','4096','-T','10000000','Replay.lean'])
const seconds=(performance.now()-begin)/1000
const audit=['Replay.verified','Replay.paProof','Replay.paSound','Replay.paConsistent','Replay.exportedNegative','Replay.exported']
const stdout=(result.stdout||'').replaceAll('\r\n','\n')
const diagnostics=(result.stderr||'')+(result.error?String(result.error):'')
const passed=result.status===0&&diagnostics.trim()===''&&audit.every(x=>stdout.includes("'"+x+"' does not depend on any axioms"))
console.log(JSON.stringify({schema:'peanlib-development-preflight-v1',engine:stamp,executableSHA256:official,preflightPassed:passed,countsTowardExactCoverage:false,stockKernelVerified:false,inputs,sourceSHA256:digest(source),seconds,leanSeconds:seconds,setupSeconds:(begin-scriptBegin)/1000,preflightTotalSeconds:(performance.now()-scriptBegin)/1000,exit:result.status,zeroAxiomMarkers:audit.filter(x=>stdout.includes("'"+x+"' does not depend on any axioms")),scratch:relative(root,dir).replaceAll('\\','/')},null,2))
if(!passed){console.error(stdout.slice(-3000));console.error(diagnostics.slice(-3000));process.exitCode=1}
