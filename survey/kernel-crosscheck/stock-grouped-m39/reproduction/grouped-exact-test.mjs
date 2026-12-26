import {readFileSync,writeFileSync,existsSync,mkdirSync,rmdirSync} from 'node:fs'
import {join,relative,dirname} from 'node:path'
import {createHash} from 'node:crypto'
import {spawnSync} from 'node:child_process'
import {fileURLToPath,pathToFileURL} from 'node:url'
import assert from 'node:assert/strict'
import {prepareStockAuthority,runCheckedGroups,validateCases,renderAudit} from './grouped-exact.mjs'

const home=process.env.USERPROFILE??process.env.HOME,repo=join(home,'peanlib')
process.env.ELAN_TOOLCHAIN='leanprover/lean4:v4.33.1'
process.env.MATHLIB_ROOT??=join(home,'landau-windows','lean','.lake','packages','mathlib')
process.env.MATHLIB_WORKSPACE??=join(home,'landau-windows','lean')
const here=dirname(fileURLToPath(import.meta.url)),work=join(here,'grouped-tool-tests');mkdirSync(work,{recursive:true})
const sha=b=>createHash('sha256').update(b).digest('hex')
function exactFile(f){
  const rel=relative(repo,f).replaceAll('\\','/')
  const got=spawnSync('git',['-C',repo,'show','HEAD:'+rel],{maxBuffer:20*1024*1024})
  assert.equal(got.status,0,got.stderr.toString())
  const bytes=readFileSync(f);assert.ok(bytes.equals(got.stdout),'Committed input changed: '+rel)
  return {path:f,sha256:sha(bytes)}
}
const ledger=JSON.parse(readFileSync(join(repo,'sources','scope-evidence.json'),'utf8'))
const fixtures=[
 {label:'checked-odd-square-cohort',module:'Mathlib.NumberTheory.Multiplicity',support:['OddSquareSupport'],keys:['int_eight_dvd','int_sq_mod_four','nat_eight_dvd'],prefix:'OddSquarePort_',sources:['Int.eight_dvd_sq_sub_one_of_odd','Int.sq_mod_four_eq_one_of_odd','Nat.eight_dvd_sq_sub_one_of_odd']},
 {label:'checked-quadratic-pell-second-recurrence-cohort',module:'Mathlib.NumberTheory.PellMatiyasevic',support:['PellGraphHost','PellRecurrenceSupport','QuadDifference','PellSecondSupport'],keys:['xy_succ_succ','xn_succ_succ','yn_succ_succ','xz_succ_succ','yz_succ_succ','pellZd_succ_succ'],prefix:'QuadPort_',sources:['Pell.xy_succ_succ','Pell.xn_succ_succ','Pell.yn_succ_succ','Pell.xz_succ_succ','Pell.yz_succ_succ','Pell.pellZd_succ_succ']}
]
const results=[],rejects=[]
function reject(label,fn){try{fn()}catch(e){rejects.push({label,error:e.message.split('\n')[0]});return}throw new Error('Unexpected acceptance: '+label)}
for(const f of fixtures){
 const src=join(repo,'survey',f.label,'evidence')
 const receipt={checkerRevision:JSON.parse(readFileSync(join(src,'evidence.json'),'utf8')).peanis,files:Object.fromEntries(['task.json','proof.json','Replay.lean','evidence.json'].map(n=>[n,exactFile(join(src,n))]))}
 const supports=f.support.map(module=>{const file=join(src,module+'.lean'),log=join(src,module+'.audit.txt');return {module,file,sha256:exactFile(file).sha256,...(existsSync(log)?{expectedLog:readFileSync(log,'utf8')}:{})}})
 const authority=f.sources.map(source=>{
  const xs=ledger.entries.filter(x=>x.source===source&&x.paCertificate?.exact_import);assert.equal(xs.length,1)
  const e=xs[0].paCertificate.exact_import,rawDeps=e.source_type_axioms??xs[0].mathlibTypeAxioms
  assert.ok(Array.isArray(rawDeps),'Explicit source deps required')
  return {source,proof:e.theorem,sourceModule:f.module,rawDeps,mode:rawDeps.length?'normalized':'raw'}
 })
 const cases=authority.map((a,i)=>{
  const path=join(src,f.prefix+f.keys[i]+'.lean');exactFile(path)
  const full=readFileSync(path,'utf8').replaceAll('\r\n','\n')
  const cut=full.indexOf('\nopen Lean Meta Elab Command in\nrun_cmd')
  assert.ok(cut>0)
  const body=full.slice(0,cut).split('\n').filter(l=>!l.startsWith('import ')).join('\n')
  return {...a,body,bodySHA256:sha(body)}
 })
 validateCases(authority,cases)
 reject(f.label+': foreign authority handle',()=>runCheckedGroups({}))
 const injection=cases[0].body+'\nrun_cmd pure ()'
 reject(f.label+': injected metaprogram',()=>validateCases(authority,[{...cases[0],body:injection,bodySHA256:sha(injection)},...cases.slice(1)]))
 reject(f.label+': repeated source',()=>validateCases(authority,[cases[0],cases[0],...cases.slice(2)]))
 reject(f.label+': repeated proof',()=>validateCases(authority,[cases[0],{...cases[1],proof:cases[0].proof},...cases.slice(2)]))
 reject(f.label+': source identity mismatch',()=>validateCases(authority,[{...cases[0],source:'Nat.add_comm'},...cases.slice(1)]))
 reject(f.label+': source module mismatch',()=>validateCases(authority,[{...cases[0],sourceModule:'Init'},...cases.slice(1)]))
 reject(f.label+': raw/normalized mismatch',()=>validateCases(authority,[{...cases[0],mode:cases[0].mode==='raw'?'normalized':'raw'},...cases.slice(1)]))
 reject(f.label+': body bytes changed',()=>validateCases(authority,[{...cases[0],body:cases[0].body+'\n'},...cases.slice(1)]))
 const handle=await prepareStockAuthority({repo,work,receipt,supports,authority,cases})
 const result=runCheckedGroups(handle,{mode:'grouped'})
 const entry0=result[0],stray=join(entry0.baselineDirectory,'unexpected-directory')
 mkdirSync(stray)
 try{reject(f.label+': nonregular support manifest entry',()=>runCheckedGroups(handle))}finally{rmdirSync(stray)}
 const object=join(entry0.baselineDirectory,'Replay.olean'),original=readFileSync(object)
 try{writeFileSync(object,Buffer.concat([original,Buffer.from([0])]));reject(f.label+': bound support object tampered',()=>runCheckedGroups(handle))}finally{writeFileSync(object,original)}
 const individualResult=f.label.includes('odd-square')?runCheckedGroups(handle,{mode:'individual'}):undefined
 results.push({fixture:f.label,sourceCount:cases.length,result,...(individualResult?{individualResult}:{})})
 console.log(JSON.stringify(results.at(-1)))
 writeFileSync(join(work,'results.json'),JSON.stringify({results,rejects},null,2)+'\n')
 // Dynamic adverse proof-source module check: run the independently
 // generated fresh code against actual group proof, but name wrong source
 // defining module, with the same freshly compiled stock Port and support.
 const entry=result[0],bad={...cases[0],sourceModule:'Init'}
 const badFile=join(entry.directory,'WrongSourceModule.lean')
 writeFileSync(badFile,renderAudit([bad],bad.mode),{flag:'wx'})
 const {checkout,environment}=await import(pathToFileURL(join(repo,'survey','workspace.mjs')).href)
 const mathlib=environment(checkout(),false)
 // Grouped Port stores its support import names; locate its unique sibling
 // stock support directory from tool output's private handle by its manifest
 // path, exposed as data below only to research tests.
 const {baselineDirectory}=entry
 assert.ok(baselineDirectory)
 const env={...mathlib,ELAN_TOOLCHAIN:'leanprover/lean4:v4.33.1',PEANLIB_GROUP_BASELINE:baselineDirectory,PEANLIB_GROUP_PORT:entry.directory,PEANLIB_GROUP_MATHLIB:entry.mathlibLib,LEAN_PATH:entry.directory+(process.platform==='win32'?';':':')+baselineDirectory+(process.platform==='win32'?';':':')+mathlib.LEAN_PATH}
 const p=spawnSync('lean',['-M','3072','WrongSourceModule.lean'],{cwd:entry.directory,env,encoding:'utf8',timeout:240000})
 assert.equal(p.status,1,p.stdout+'\n'+p.stderr)
 assert.match(p.stdout,/actual source module mismatch/)
 rejects.push({label:f.label+': actual wrong source module rejected by fresh stock kernel',error:p.stdout.trim().split('\n').at(-1)})
 writeFileSync(join(work,'results.json'),JSON.stringify({results,rejects},null,2)+'\n')
}
