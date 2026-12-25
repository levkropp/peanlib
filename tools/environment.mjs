import {spawnSync,spawn,execFile} from 'node:child_process'
import {promisify} from 'node:util'
import {createInterface} from 'node:readline'
import {existsSync,readFileSync,writeFileSync,mkdirSync} from 'node:fs'
import {join,resolve,dirname} from 'node:path'
import {fileURLToPath} from 'node:url'
import {createHash} from 'node:crypto'
import assert from 'node:assert/strict'

export const root=fileURLToPath(new URL('../',import.meta.url))
export const here=(...path)=>join(root,...path)
export const read=path=>readFileSync(here(path),'utf8').replaceAll('\r\n','\n')
export const json=path=>JSON.parse(read(path))
export const sha=data=>createHash('sha256').update(data).digest('hex')
export function save(path,text){
  mkdirSync(dirname(here(path)),{recursive:true})
  writeFileSync(here(path),text)
}
export const line=x=>JSON.stringify(x)+'\n'
export const pretty=x=>JSON.stringify(x,null,2)+'\n'
// Historical v0.0.1 pin remains the foundation and provenance of existing receipts.
export const pin='eeb77c79c5cb80abfa709301af9cc02f0c346081'
// Optional, explicit stock-only v0.0.2 candidate. It does not change the
// legacy checkout, library evidence or default verification route.
// Public candidate source: levkropp/peanis branch v0.0.2-stock-candidate.
export const checkedPin='5ec2bb3e7d589dc418d246a1c425bdadf5f21fb0'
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
export function assertFastPeanis(){
  assert.ok(fastPeanis&&existsSync(fastExe),'Set PEANIS_FAST_ROOT to a built approved v0.0.2 checked stock candidate.')
  assert.equal(git(fastPeanis,'rev-parse','HEAD'),checkedPin,'Unexpected checked Peanis revision')
  assert.equal(git(fastPeanis,'status','--porcelain','--untracked-files=no'),'','Modified checked Peanis checkout')
  assert.deepEqual(JSON.parse(run(fastExe,['version'],{cwd:fastPeanis})),{ok:true,lean:'4.33.1',name:'peanis',version:'0.0.2'})
}
export const fastCLI=(args,status=0)=>run(fastExe,args,{cwd:fastPeanis,status})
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
