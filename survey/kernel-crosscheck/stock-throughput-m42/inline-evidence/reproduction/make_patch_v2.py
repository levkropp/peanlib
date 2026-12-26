from pathlib import Path
import difflib
P=Path.home()/'peanlib';R=Path(__file__).resolve().parent;out=R/'candidate'
parts=[]
for name in ['scope-grouped-runner.mjs','scope-grouped-universe-runner.mjs']:
 f=P/'survey'/name;old=f.read_text(encoding='utf8');s=old
 s=s.replace("import {supplementalCoverage} from '../tools/scope-coverage.mjs'","import {supplementalCoverage} from '../tools/scope-coverage.mjs'\nimport {planTypeProbe,observedProbeLog,parseObservedDeps} from './type-probe-plan.mjs'")
 s=s.replace(" const comparison=host+"," const baseComparison=host+")
 s=s.replace(" writeFileSync(join(batch,'GroupedPort.lean'),comparison)\n","")
 s=s.replace(" assert.equal(lean(['--root=.','-o','GroupedPort.olean','GroupedPort.lean'],env),expectedLog(proofs))\n","")
 oldblock=""" const probe=head+selected.map(c=>auditBlock(c,'probe',[])).join('\\n');writeFileSync(join(batch,'TypeProbe.lean'),probe)
 // The probe classifies modes; no exact credit from it. Both mode-specific
 // fresh files are separately executed, never mixing a typed-let and raw declaration.
 const probeLog=lean(['TypeProbe.lean'],env),probeLines=probeLog.trimEnd().split('\\n');assert.equal(probeLines.length,selected.length*2)
 const deps=new Map(selected.map((c,i)=>{assert.equal(probeLines[2*i+1]+'\\n',expectedLog([proofOf(c[0])]));return[c[0],JSON.parse(probeLines[2*i])]}))
"""
 newblock=""" // Optional inline classification only for new/uncredited sources.
 // Existing comparison hashes remain exactly reproducible in legacy mode.
 const requested=process.env.PEANLIB_INLINE_TYPE_PROBE==='1'
 const existingTypeSources=requested?new Set(json('sources/scope-evidence.json').entries.map(e=>e.source)):new Set()
 const plan=planTypeProbe({requested,host,sources:selected.map(c=>c[1]),existing:existingTypeSources,baseComparison,head,
   probeBlocks:selected.map(c=>auditBlock(c,'probe',[])).join('\\n')})
 const comparison=plan.comparison
 writeFileSync(join(batch,'GroupedPort.lean'),comparison)
 const ordinaryPortLog=expectedLog(proofs)
 const portLog=lean(['--root=.','-o','GroupedPort.olean','GroupedPort.lean'],env)
 let separateProbeLog
 if(!plan.inline){
  assert.equal(portLog,ordinaryPortLog)
  writeFileSync(join(batch,'TypeProbe.lean'),plan.probe)
  separateProbeLog=lean(['TypeProbe.lean'],env)
 }
 const probeLog=observedProbeLog(plan,portLog,ordinaryPortLog,separateProbeLog)
 if(plan.inline)writeFileSync(join(batch,'TypeProbe.inline.log'),probeLog)
 // Classification does not confer exact credit. The following actual raw
 // and normalized fresh imports, type/axiom checks and opaque-inclusive
 // proof-source exclusion remain unchanged and mandatory.
 const observed=parseObservedDeps(probeLog,proofs,expectedLog)
 const deps=new Map(selected.map((c,i)=>[c[0],observed[i]]))
"""
 assert s.count(oldblock)==1,name
 s=s.replace(oldblock,newblock)
 assert s.count("const comparison=")==1 and s.count("lean(['--root=.','-o','GroupedPort.olean','GroupedPort.lean'],env)")==1
 (out/name).write_text(s,encoding='utf8',newline='\n')
 parts.extend(difflib.unified_diff(old.splitlines(keepends=True),s.splitlines(keepends=True),fromfile='a/survey/'+name,tofile='b/survey/'+name))
helper=(out/'type-probe-plan.mjs').read_text(encoding='utf8')
parts.extend(difflib.unified_diff([],helper.splitlines(keepends=True),fromfile='/dev/null',tofile='b/survey/type-probe-plan.mjs'))
(R/'inline-typeprobe-v2.patch').write_text(''.join(parts),encoding='utf8',newline='\n')
