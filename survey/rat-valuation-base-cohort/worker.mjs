import {read,here,json,sha,run,line} from '../../../tools/environment.mjs'
import {prover,saveResult,installReplayArtifacts} from '../../../tools/prover.mjs'
import {mkdirSync,writeFileSync,existsSync,rmdirSync,readdirSync} from 'node:fs'
import {join} from 'node:path'
import {proposition,comparisonLemmas,supportIds,auxiliaryProofs} from '../../../survey/nat-valuation-more/canonical-bridge.mjs'
import {helpers} from '../../../survey/nat-valuation-more/valuation-helpers-next.mjs'
const base=here('.work/rat-valuation/new-graph'),stock={...process.env,LEAN_PATH:'',LEAN_SRC_PATH:''}
const worker=prover([...json('pa.json'),...helpers])
const plans=JSON.parse(read('.work/rat-valuation/new-graph/plans.json')).filter(p=>p.id!=='valuation_identity')
function checkedSupportTail(current,aux){
 const coreStart='/- Two independent de Bruijn indices.'
 const legacyTail='/- Reduce memory during independent replay.'
 const checkedTail='namespace PeanisMeta.Direct'
 const c=current.indexOf(coreStart),d=current.indexOf(checkedTail)
 if(c<0||d<0)throw Error('expected checked standalone core')
 const currentCore=current.slice(c,d)
 let longest=''
 for(const x of aux){
  const a=x.prelude.indexOf(coreStart),b=x.prelude.indexOf(legacyTail)
  if(a<0||b<0||x.prelude.slice(a,b)!==currentCore)throw Error('incompatible exact checker core source in power total support')
  const tail=x.prelude.slice(b)
  if(tail.length>longest.length)longest=tail
 }
 for(const x of aux){
  const tail=x.prelude.slice(x.prelude.indexOf(legacyTail))
  if(!longest.startsWith(tail.trimEnd()))throw Error('incompatible legacy support tail')
 }
 return longest
}
const results=[]
mkdirSync(join(base,'evidence'),{recursive:true})
for(const p of plans){
 const dir=join(base,'evidence',p.id)
 if(existsSync(dir)&&!existsSync(join(dir,'Replay.lean'))){if(readdirSync(dir).length===0)rmdirSync(dir);else throw Error('unexpected partial evidence directory '+dir)}
 try{
  const start=performance.now()
  let retained=false
  if(!existsSync(join(dir,'Replay.lean'))){
   const result=await worker.verify(p.task,[p.task[0],p.task[1],p.proof],{retainArtifacts:true,receiptMode:'checked'})
   if(!result.ok)throw Error('PA trial or proof failed '+JSON.stringify(result.trial))
   saveResult(result,dir);retained=installReplayArtifacts(result,dir)
   console.log('PA VERIFIED',p.id,result.summary.peanis,Math.round(performance.now()-start)+'ms',retained?'retained audited object':'fresh compile')
  }
  if(!retained&&!existsSync(join(dir,'Replay.olean')))run('lean',['--root=.','-o','Replay.olean','Replay.lean'],{cwd:dir,env:stock})
  const needs=supportIds(p.ast),aux=auxiliaryProofs([{id:'new_rat_valuation',needs}])
  const [statement,logical]=proposition(p.ast),replay=read('.work/rat-valuation/new-graph/evidence/'+p.id+'/Replay.lean')
  const prelude=replay.slice(0,replay.indexOf('\nnamespace Replay\n')),extension=checkedSupportTail(prelude,aux)
  const neg=replay.match(/^theorem exportedNegative :\n    (.+) :=$/m)?.[1]
  if(!neg)throw Error('missing independent negative export')
  const graph='import Replay\n'+extension+'\n'+comparisonLemmas()+'\n'+aux.map(a=>a.cert).join('\n')+'\nnamespace Peanlib.Structural\nopen Peanlib.Compare\nset_option maxRecDepth 16384\nset_option maxHeartbeats 32000000\ntheorem equivalent : '+neg+' ↔ '+statement+' :=\n  '+logical+'\ntheorem original : '+statement+' := equivalent.mp Replay.exportedNegative\nend Peanlib.Structural\n#print axioms Peanlib.Structural.equivalent\n#print axioms Peanlib.Structural.original\n'
  writeFileSync(join(dir,'GraphBridge.lean'),graph)
  writeFileSync(join(dir,'graph-support.json'),JSON.stringify(aux.map(a=>({id:a.id,task:a.task,replay:a.replay})),null,2)+'\n')
  const audit=run('lean',['--root=.','-o','GraphBridge.olean','GraphBridge.lean'],{cwd:dir,env:{...stock,LEAN_PATH:dir}})
  if(audit.includes('depends on axioms:')||!audit.includes("'Peanlib.Structural.equivalent' does not depend on any axioms")||!audit.includes("'Peanlib.Structural.original' does not depend on any axioms"))throw Error(audit)
  writeFileSync(join(dir,'GraphBridge.log'),audit)
  console.log('GRAPH VERIFIED',p.id,Math.round(performance.now()-start)+'ms')
  results.push(p.id)
 }catch(e){console.log('FAIL',p.id,e.message)}
 writeFileSync(join(base,'verified-graphs.json'),JSON.stringify(results,null,2)+'\n')
}
await worker.close()
