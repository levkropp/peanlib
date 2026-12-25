import {read,here,json,sha,line,run} from '../../tools/environment.mjs'
import {loadCatalog} from '../../survey/catalog.mjs'
import {prover,saveResult,installReplayArtifacts} from '../../tools/prover.mjs'
import {mkdirSync,writeFileSync,existsSync,copyFileSync} from 'node:fs'
import {join,delimiter} from 'node:path'
const base=here('.work/fin-graphs5'),out=join(base,'evidence')
mkdirSync(out,{recursive:true})
const rows=json('pa.json'),worker=prover(rows)
const plans=JSON.parse(read('.work/fin-graphs5/plans.json'))
const groups=Map.groupBy(plans,x=>x.id),idx=Number(process.argv[2]??0),jobs=Number(process.argv[3]??1)
const srcs=new Map()
for(const {path,decls} of loadCatalog().files.values())for(const [n,,k] of decls)if(k==='t')srcs.set(n,'Mathlib.'+path.replaceAll('/','.'))
const stock={...process.env,LEAN_PATH:'',LEAN_SRC_PATH:''},mathlib=process.env.LEAN_PATH
if(!mathlib)throw Error('Needs pinned Mathlib LEAN_PATH')
const exactName=(i)=>'Peanlib.FinGraphs.exact_'+i
const proofText=(r,i)=>'theorem exact_'+i+' : type_of% @'+r.name+' := by\n'+(r.binders.length?'  intro '+r.binders.join(' ')+'\n':'')+'  have certificate := Replay.arithmetic '+r.args.join(' ')+'\n  exact '+r.host+'\n'
const log=[],timings=[];const recordTiming=(x)=>{timings.push(x);writeFileSync(join(base,'timings-'+idx+'.json'),JSON.stringify(timings,null,2)+String.fromCharCode(10))}
for(const [j,[id,batch]] of [...groups].entries()){
 if(j%jobs!==idx)continue
 const dir=join(out,id);const phase={id,sources:batch.length,verified:0,paMs:0,replayInterpretationCompileMs:0,exactMs:0,freshMs:0};let t=performance.now(),retained=false
 try{
   if(!existsSync(dir)){
    const p=batch[0],res=await worker.verify(p.task,[p.task[0],p.task[1],p.proof],{retainArtifacts:true});if(!res.ok||!res.arithmeticSource){ phase.paMs=performance.now()-t; console.log('PA MISS',id,JSON.stringify(res.trial)); continue }
    saveResult(res,dir)
    retained=installReplayArtifacts(res,dir);phase.retained=retained
   }
   phase.paMs=performance.now()-t;t=performance.now();
   const env={...stock,LEAN_PATH:dir+delimiter+mathlib}
   if(!retained){run('lean',['--root=.','-o','Replay.olean','Replay.lean'],{cwd:dir,env:stock});run('lean',['--root=.','-o','Arithmetic.olean','Arithmetic.lean'],{cwd:dir,env:{...stock,LEAN_PATH:dir}})}
   copyFileSync(join(base,'GraphSupport.lean'),join(dir,'GraphSupport.lean'))
   const supportAudit=run('lean',['--root=.','-o','GraphSupport.olean','GraphSupport.lean'],{cwd:dir,env:stock})
   if(supportAudit!==['sub','min','max','div','mod'].map(tag=>"'Peanlib.SubgraphSupport."+tag+"Graph' does not depend on any axioms\n").join(''))throw Error(supportAudit)
   phase.replayInterpretationCompileMs=performance.now()-t;t=performance.now()
   const src='import GraphSupport\nimport Arithmetic\n'+[...new Set(batch.map(r=>srcs.get(r.name)))].map(m=>'import '+m).join('\n')+'\nnamespace Peanlib.FinGraphs\nset_option maxHeartbeats 8000000\n'
   let good=batch.map((r,i)=>[r,i])
   while(good.length){
    const body=src+good.map(([r,i])=>proofText(r,i)).join('\n')+'\nend Peanlib.FinGraphs\n'+good.map(([,i])=>'#print axioms '+exactName(i)).join('\n')+'\n'
    writeFileSync(join(dir,'FinExact.lean'),body)
    try{
      const stdout=run('lean',['--root=.','-o','FinExact.olean','FinExact.lean'],{cwd:dir,env})
      if(good.every(([,i])=>stdout.includes("'"+exactName(i)+"' does not depend on any axioms"))){break}
      // Drop nonzero-axiom theorems instead of weakening the audit.
      const next=good.filter(([,i])=>stdout.includes("'"+exactName(i)+"' does not depend on any axioms"))
      if(next.length===good.length)break
      good=next
    }catch(e){
      // Retry individually by locating the source span in the compiler errors.
      const failed=Array.from(e.message.matchAll(/FinExact\.lean:(\d+):\d+: error:/g),m=>Number(m[1]))
      let offset=src.split('\n').length
      const reject=new Set()
      for(const [r,i] of good){const len=proofText(r,i).split('\n').length; if(failed.some(n=>n>=offset&&n<offset+len))reject.add(i);offset+=len}
      console.log('EXACT MISS',id,e.message.slice(-350))
      if(!reject.size){good=[];break}
      good=good.filter(([,i])=>!reject.has(i))
    }
   }
   phase.exactMs=performance.now()-t;t=performance.now();
   if(!good.length)continue
   const check='import FinExact\nopen Lean Elab Command\nrun_cmd liftTermElabM do\n  let pairs : Array (Name × Name × Name) := #['+good.map(([r,i])=>'(`'+r.name+',`'+exactName(i)+',`Peanlib.FinGraphs.checked_'+i+')').join(',')+']\n  for (src, exact, checked) in pairs do\n    let env ← getEnv\n    let some info := env.find? src | throwError "source missing"\n    let some (.thmInfo derived) := env.find? exact | throwError "exact theorem missing"\n    if derived.value.getUsedConstants.contains src then throwError "source theorem used as proof"\n    unless derived.value.getUsedConstants.contains `Replay.arithmetic do throwError "PA export missing"\n    addDecl (.thmDecl {name := checked, levelParams := info.levelParams, type := info.type, value := .const exact []})\n'+good.map(([,i])=>'#print axioms Peanlib.FinGraphs.checked_'+i).join('\n')+'\n'
   writeFileSync(join(dir,'CheckFinExact.lean'),check)
   const stdout=run('lean',['CheckFinExact.lean'],{cwd:dir,env})
   if(!good.every(([,i])=>stdout.includes("'Peanlib.FinGraphs.checked_"+i+"' does not depend on any axioms")))throw Error(stdout)
   phase.freshMs=performance.now()-t;phase.verified=good.length;
   const rec=JSON.parse(read('.work/fin-graphs5/evidence/'+id+'/evidence.json'))
   for(const [r,i] of good)log.push({source:r.name,id,theorem:exactName(i),checked:'Peanlib.FinGraphs.checked_'+i,task:r.task,arithmeticStatement:r.ast,bridgePath:id+'/FinExact.lean',freshPath:id+'/CheckFinExact.lean',evidence:rec.sha256})
   writeFileSync(join(base,'results-'+idx+'.json'),JSON.stringify(log,null,2)+'\n')
   console.log('VERIFIED',id,good.map(([r])=>r.name).join(','), 'total',log.length)
 }catch(e){console.log('FAIL',id,e.message.slice(-900))}finally{recordTiming(phase)}
}
await worker.close()






