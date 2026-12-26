import {readFileSync,writeFileSync,mkdirSync,realpathSync,existsSync} from 'node:fs'
import {join,dirname,delimiter,resolve,relative,isAbsolute} from 'node:path'
import {spawnSync} from 'node:child_process'
import {fileURLToPath,pathToFileURL} from 'node:url'
import assert from 'node:assert/strict'
const home=process.env.USERPROFILE??process.env.HOME,repo=join(home,'peanlib')
process.env.MATHLIB_ROOT??=join(home,'landau-windows','lean','.lake','packages','mathlib')
process.env.MATHLIB_WORKSPACE??=join(home,'landau-windows','lean')
const here=dirname(fileURLToPath(import.meta.url)),data=JSON.parse(readFileSync(join(here,'grouped-tool-tests','results.json'),'utf8'))
const out=join(here,'grouped-tool-tests','closure-stock-v2');mkdirSync(out,{recursive:true})
const {checkout,environment}=await import(pathToFileURL(join(repo,'survey','workspace.mjs')).href)
const mathlib=environment(checkout(),false)
const results=[]
const q=JSON.stringify
for(const [i,fixture] of data.results.entries()){
 const good=fixture.result[0],cases=good.fresh.flatMap(x=>x.cases)
 const names=['Replay.exportedNegative',...cases.flatMap(c=>[c.source,c.proof])]
 const text='import GroupedExactPort\nimport Lean.Util.CollectAxioms\nopen Lean Elab Command\nrun_cmd do\n  let env ← getEnv\n  for m in env.header.moduleNames do\n    IO.println ((toJson ("module", m.toString, (← findOLean m).toString)).compress)\n  for s in ['+names.map(q).join(', ')+'] do\n    let some idx := env.getModuleIdxFor? s.toName | throwError "declaration not imported"\n    let name := env.header.moduleNames[idx.toNat]!\n    IO.println ((toJson ("declaration", s, name.toString, (← findOLean name).toString)).compress)\n'
 const name='ActualClosure'+i+'.lean';writeFileSync(join(out,name),text,{flag:'wx'})
 const host={...mathlib,LEAN_PATH:good.directory+delimiter+good.baselineDirectory+delimiter+mathlib.LEAN_PATH}
 const p=spawnSync('lean',['-M','3072',name],{cwd:out,env:host,encoding:'utf8',timeout:240000,maxBuffer:16*1024*1024})
 assert.equal(p.status,0,p.stdout+'\n'+p.stderr);assert.equal(p.stderr,'')
 writeFileSync(join(out,'ActualClosure'+i+'.log'),p.stdout)
 const normalize=x=>x.length===3?[x[0],x[1][0],x[1][1]]:x
 const parsed=p.stdout.trim().split(/\r?\n/).map(x=>JSON.parse(x))
 // Lean tuples associate to the right; flatten the serialized pair chain.
 const flat=(x)=>Array.isArray(x)?x.flatMap(flat):[x]
 const rows=parsed.map(flat)
 const modules=new Map(rows.filter(x=>x[0]==='module').map(([,n,path])=>[n,realpathSync(path)]))
 const declarations=rows.filter(x=>x[0]==='declaration').map(([,n,m,path])=>({name:n,module:m,path:realpathSync(path)}))
 assert.equal(modules.get('Replay'),realpathSync(join(good.baselineDirectory,'Replay.olean')))
 assert.equal(modules.get('GroupedExactPort'),realpathSync(join(good.directory,'GroupedExactPort.olean')))
 const roots=[good.directory,good.baselineDirectory,...mathlib.LEAN_PATH.split(delimiter)].filter(existsSync).map(x=>realpathSync(x))
 function under(root,path){const rel=relative(root,path);return rel!==''&&rel!=='..'&&!rel.startsWith('..'+(process.platform==='win32'?'\\':'/'))&&!isAbsolute(rel)}
 assert.ok([...modules.values()].every(p=>roots.some(root=>under(root,p))),'actual imported module outside exact search path')
 for(const c of cases){
  const src=declarations.find(x=>x.name===c.source),proof=declarations.find(x=>x.name===c.proof)
  assert.ok(src&&proof&&src.module===(fixture.fixture.includes('odd-square')?'Mathlib.NumberTheory.Multiplicity':'Mathlib.NumberTheory.PellMatiyasevic')&&proof.module==='GroupedExactPort')
  assert.equal(proof.path,modules.get('GroupedExactPort'));assert.equal(src.path,modules.get(src.module))
 }
 for(const n of modules.keys()){
  const path=modules.get(n)
  if(under(good.baselineDirectory,path))assert.equal(path,realpathSync(join(good.baselineDirectory,n+'.olean')))
 }
 const result={fixture:fixture.fixture,moduleCount:modules.size,declarations}
 results.push(result);console.log(JSON.stringify(result))
}
writeFileSync(join(out,'results.json'),JSON.stringify(results,null,2)+'\n')
