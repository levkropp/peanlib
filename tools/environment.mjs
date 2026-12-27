import {spawnSync,spawn,execFile} from 'node:child_process'
import {promisify} from 'node:util'
import {createInterface} from 'node:readline'
import {existsSync,readFileSync,writeFileSync,mkdirSync} from 'node:fs'
import {join,resolve,dirname} from 'node:path'
import {fileURLToPath} from 'node:url'
import {createHash} from 'node:crypto'
import assert from 'node:assert/strict'
import {loadStorage} from './artifact-storage.mjs'
import {readScopeSnapshot,scopePath} from './scope-ledger-storage.mjs'

export const root=fileURLToPath(new URL('../',import.meta.url))
export const here=(...path)=>join(root,...path)
export const artifactStorage=loadStorage(root)
export const readArtifactBytes=(path,expected)=>artifactStorage.bytes(path,expected)
export const read=path=>path===scopePath?readScopeSnapshot(root).legacyText:readArtifactBytes(path).toString('utf8').replaceAll('\r\n','\n')
export const json=path=>path===scopePath?readScopeSnapshot(root).ledger:JSON.parse(read(path))
export const sha=data=>createHash('sha256').update(data).digest('hex')
export function save(path,text){
  assert.ok(!artifactStorage.entry(path),'Registered immutable compressed artifact; use a fresh output or explicitly restore')
  assert.notEqual(resolve(here(path)),resolve(here(scopePath)),'Use merge-scope-evidence.mjs for canonical scope ledger writes')
  mkdirSync(dirname(here(path)),{recursive:true})
  writeFileSync(here(path),text)
}
export const line=x=>JSON.stringify(x)+'\n'
export const pretty=x=>JSON.stringify(x,null,2)+'\n'
// Historical v0.0.1 pin remains the foundation and provenance of existing receipts.
export const pin='eeb77c79c5cb80abfa709301af9cc02f0c346081'
// Optional, explicit stock-only v0.0.2 release. It does not change the
// legacy checkout, library evidence or default verification route.
// Public source: levkropp/peanis release v0.0.2.
export const checkedPin='5ec2bb3e7d589dc418d246a1c425bdadf5f21fb0'
// Separate verified stock v0.0.3 release, never relabel old receipts.
export const combinedPin='0635186e36a48abecdb8b6631ecef31db10b353a'
export const combinedPeanis=process.env.PEANIS_FAST_ROOT_V3?resolve(process.env.PEANIS_FAST_ROOT_V3):null
export const fastPeanis=process.env.PEANIS_FAST_ROOT?resolve(process.env.PEANIS_FAST_ROOT):null
export const fastExe=fastPeanis&&join(fastPeanis,'.lake','build','bin',process.platform==='win32'?'peanis.exe':'peanis')
export const peanis=process.env.PEANIS_ROOT?resolve(process.env.PEANIS_ROOT):
  here('..','peanis')
export const exe=peanis&&join(peanis,'.lake','build','bin',process.platform==='win32'?'peanis.exe':'peanis')
export function run(cmd,args,{status=0,cwd=root,...options}={}){
  const p=spawnSync(cmd,args,{cwd,encoding:'utf8',timeout:1800000,maxBuffer:256<<20,windowsHide:true,...options})
  if(p.error)throw p.error
  if(p.status!==status)throw Error(cmd+' '+args.join(' ')+' returned '+(p.signal||p.status)+'\n'+(p.stderr||'').slice(-1000)+'\n'+(p.stdout||'').slice(-1800))
  return p.stdout.replaceAll('\r\n','\n')
}
const execute=promisify(execFile)
export async function runAsync(cmd,args,{status=0,cwd=root,timeout=1800000,maxBuffer=256<<20,windowsHide=true,...options}={}){
  let p
  try{
    p=await execute(cmd,args,{cwd,encoding:'utf8',timeout,maxBuffer,windowsHide,...options})
  }catch(e){
    if(typeof e.code==='number'&&e.code===status)return (e.stdout??'').replaceAll('\r\n','\n')
    if(e.stdout===undefined&&e.stderr===undefined)throw e
    throw Error(cmd+' '+args.join(' ')+' returned '+(e.signal||e.code)+'\n'+(e.stderr||'').slice(-1000)+'\n'+(e.stdout||'').slice(-1800))
  }
  if(status!==0)throw Error(cmd+' '+args.join(' ')+' returned '+status+'\n'+(p.stderr||'').slice(-1000)+'\n'+(p.stdout||'').slice(-1800))
  return p.stdout.replaceAll('\r\n','\n')
}
export const git=(cwd,...args)=>run('git',['--no-replace-objects','-c','safe.directory='+resolve(cwd).replaceAll('\\','/'),'-C',cwd,...args]).trimEnd()
export function checkerPin(){
  assert.equal(git(peanis,'rev-parse','HEAD'),pin,'Unexpected Peanis revision')
  assert.equal(git(peanis,'status','--porcelain','--untracked-files=no'),'','Modified Peanis checkout')
}
export function assertPeanis(){
  checkerPin()
  assert.ok(peanis,'Set PEANIS_ROOT to the Peanis v0.0.1 checkout.')
  assert.ok(existsSync(exe),'Build Peanis first using lake build in '+peanis)
  assert.deepEqual(JSON.parse(run(exe,['version'],{cwd:peanis})),{ok:true,lean:'4.33.1',name:'peanis',version:'0.0.1'})
}
export const cli=(args,status=0)=>run(exe,args,{cwd:peanis,status})
export const isCheckedPin=revision=>revision===checkedPin||revision===combinedPin
export const preferredCheckedPin=()=>combinedPeanis?combinedPin:checkedPin
export const hasFastPeanis=()=>Boolean(combinedPeanis||fastPeanis)
export function checkedConfig(revision=preferredCheckedPin()){
  assert.ok(isCheckedPin(revision),'Unapproved checked Peanis revision')
  const combined=revision===combinedPin
  const cwd=combined?combinedPeanis:fastPeanis
  const exe=cwd&&join(cwd,'.lake','build','bin',process.platform==='win32'?'peanis.exe':'peanis')
  return {revision,cwd,exe,combined,version:combined?'0.0.3':'0.0.2',envVar:combined?'PEANIS_FAST_ROOT_V3':'PEANIS_FAST_ROOT'}
}
export function assertFastPeanis(revision=preferredCheckedPin()){
  const config=checkedConfig(revision)
  assert.ok(config.cwd&&existsSync(config.exe),'Set '+config.envVar+' to the built approved '+config.version+' stock checker.')
  assert.equal(git(config.cwd,'rev-parse','HEAD'),revision,'Unexpected checked Peanis revision')
  assert.equal(git(config.cwd,'status','--porcelain','--untracked-files=no'),'','Modified checked Peanis checkout')
  assert.deepEqual(JSON.parse(run(config.exe,['version'],{cwd:config.cwd})),{ok:true,lean:'4.33.1',name:'peanis',version:config.version})
  return config
}
export const fastCLI=(args,status=0,revision=preferredCheckedPin())=>{
 const c=checkedConfig(revision)
 return run(c.exe,args,{cwd:c.cwd,status})
}
export function trialService(){
  assertPeanis()
  const child=spawn(exe,['serve'],{cwd:peanis,windowsHide:true,stdio:['pipe','pipe','inherit']})
  const out=createInterface({input:child.stdout,crlfDelay:Infinity})[Symbol.asyncIterator]()
  const exit=new Promise((res,rej)=>{child.on('error',rej);child.on('close',res)})
  return {
    async check(req){
      child.stdin.write(line(req))
      const reply=await out.next()
      assert.ok(!reply.done,'Peanis closed the check stream')
      return JSON.parse(reply.value)
    },
    async close(){
      child.stdin.end()
      assert.equal(await exit,0,'Peanis serve failed')
    }
  }
}
export async function trialSession(work){
  const session=trialService()
  try{return await work(session.check)}finally{await session.close()}
}
