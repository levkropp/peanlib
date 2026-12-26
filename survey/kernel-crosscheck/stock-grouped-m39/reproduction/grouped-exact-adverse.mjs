import {readFileSync,writeFileSync,mkdirSync} from 'node:fs'
import {join,dirname,delimiter} from 'node:path'
import {spawnSync} from 'node:child_process'
import {fileURLToPath,pathToFileURL} from 'node:url'
import assert from 'node:assert/strict'
import {renderAudit} from './grouped-exact.mjs'
const home=process.env.USERPROFILE??process.env.HOME,repo=join(home,'peanlib')
process.env.MATHLIB_ROOT??=join(home,'landau-windows','lean','.lake','packages','mathlib')
process.env.MATHLIB_WORKSPACE??=join(home,'landau-windows','lean')
const here=dirname(fileURLToPath(import.meta.url))
const results=JSON.parse(readFileSync(join(here,'grouped-tool-tests','results.json'),'utf8'))
const good=results.results[0].result[0],out=join(here,'grouped-tool-tests','adverse-stock');mkdirSync(out,{recursive:true})
const {checkout,environment}=await import(pathToFileURL(join(repo,'survey','workspace.mjs')).href)
const mathlib=environment(checkout(),false)
const host={...mathlib,ELAN_TOOLCHAIN:'leanprover/lean4:v4.33.1',PEANLIB_GROUP_BASELINE:good.baselineDirectory,PEANLIB_GROUP_PORT:good.directory,PEANLIB_GROUP_MATHLIB:good.mathlibLib,LEAN_PATH:good.directory+delimiter+good.baselineDirectory+delimiter+mathlib.LEAN_PATH}
const cases=good.fresh[0].cases.map(x=>({...x,mode:'normalized',sourceModule:'Mathlib.NumberTheory.Multiplicity'}))
const records=[]
function fail(name,source,diagnostic,extra=[],environment=host){
 const path=join(out,name+'.lean');writeFileSync(path,source,{flag:'wx'})
 const p=spawnSync('lean',['-M','3072',name+'.lean'],{cwd:out,env:environment,encoding:'utf8',timeout:240000})
 writeFileSync(join(out,name+'.stdout.log'),p.stdout??'')
 writeFileSync(join(out,name+'.stderr.log'),p.stderr??'')
 assert.equal(p.status,1,p.stdout+'\n'+p.stderr)
 assert.match(p.stdout,diagnostic)
 for(const d of extra)assert.match(p.stdout,d)
 records.push({test:name,status:p.status,diagnostic:diagnostic.source})
 console.log(JSON.stringify(records.at(-1)))
}
fail('WrongSourceModule',renderAudit([{...cases[0],sourceModule:'Init'}],'normalized'),/actual source module mismatch/)
fail('WrongArtifactPath',renderAudit([cases[0]],'normalized'),/group module artifact path mismatch/,[],{...host,PEANLIB_GROUP_PORT:results.results[1].result[0].directory})
fail('WrongProofForSource',renderAudit([{...cases[0],proof:cases[2].proof}],'normalized'),/actual raw type conversion failed/)
const inc=readFileSync(join(here,'GroupedAudit.lean.inc'),'utf8')
const opaque='import Replay\nimport OddSquareSupport\nimport Lean.Util.CollectAxioms\n'+
'namespace Peanlib.Adverse\nopaque hidden {k : Nat} (hk : Odd k) : 8 ∣ k ^ 2 - 1 := Nat.eight_dvd_sq_sub_one_of_odd hk\ntheorem saved {k : Nat} (hk : Odd k) : 8 ∣ k ^ 2 - 1 := hidden hk\nend Peanlib.Adverse\n'+inc+'\n'+
'run_cmd liftTermElabM do\n  let env ← getEnv\n  let src := "Nat.eight_dvd_sq_sub_one_of_odd".toName\n  let hidden := "Peanlib.Adverse.hidden".toName\n  let saved := "Peanlib.Adverse.saved".toName\n  let some (.opaqueInfo opaqueValue) := env.find? hidden | throwError "opaque alias absent"\n  let some (.thmInfo savedValue) := env.find? saved | throwError "saved theorem absent"\n  unless savedValue.value.getUsedConstants.contains hidden && !savedValue.value.getUsedConstants.contains src do throwError "not indirect"\n  unless opaqueValue.value.getUsedConstants.contains src do throwError "opaque proof not connected"\n  IO.println "actual opaque alias carries forbidden source; saved theorem sees alias only"\n  Peanlib.GroupAudit.audit "Nat.eight_dvd_sq_sub_one_of_odd" "Peanlib.Adverse.saved" "Mathlib.NumberTheory.Multiplicity" "port" #["propext"] ["Nat.eight_dvd_sq_sub_one_of_odd"] 0\n'
fail('OpaqueAlias',opaque,/actual source theorem used transitively \(opaque-inclusive\)/,[/actual opaque alias carries forbidden source; saved theorem sees alias only/])
writeFileSync(join(out,'results.json'),JSON.stringify(records,null,2)+'\n')
