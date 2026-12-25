import {read,here,json,sha,line,run} from '../../tools/environment.mjs'
import {loadCatalog} from '../../survey/catalog.mjs'
import {prover,saveResult} from '../../tools/prover.mjs'
import {mkdirSync,writeFileSync,existsSync} from 'node:fs'
import {join,delimiter} from 'node:path'
const base=here('.work/fin-linear-stage'),out=join(base,'evidence2')
mkdirSync(out,{recursive:true})
const rows=json('pa.json'),worker=prover(rows)
const plans=JSON.parse(read('.work/fin-linear-stage/plans2.json'))
const groups=Map.groupBy(plans,x=>x.id),idx=Number(process.argv[2]??0),jobs=Number(process.argv[3]??1)
const srcs=new Map()
for(const {path,decls} of loadCatalog().files.values())for(const [n,,k] of decls)if(k==='t')srcs.set(n,'Mathlib.'+path.replaceAll('/','.'))
const stock={...process.env,LEAN_PATH:'',LEAN_SRC_PATH:''},mathlib=process.env.LEAN_PATH
if(!mathlib)throw Error('Needs pinned Mathlib LEAN_PATH')
const exactName=(i)=>'Peanlib.FinLinear.exact_'+i
const proofText=(r,i)=>'theorem exact_'+i+' : type_of% @'+r.name+' := by\n'+(r.binders.length?'  intro '+r.binders.join(' ')+'\n':'')+(r.finEq?'  apply Fin.eq_of_val_eq\n':'')+'  exact Replay.arithmetic '+r.args.join(' ')+'\n'
const log=[]
for(const [j,[id,batch]] of [...groups].entries()){
 if(j%jobs!==idx)continue
 const dir=join(out,id)
 try{
   if(!existsSync(dir)){
    const p=batch[0],res=await worker.verify(p.task,[p.task[0],p.task[1],p.proof]);if(!res.ok||!res.arithmeticSource){ console.log('PA MISS',id,JSON.stringify(res.trial)); continue }
    saveResult(res,dir)
   }
   const env={...stock,LEAN_PATH:dir+delimiter+mathlib}
   run('lean',['--root=.','-o','Replay.olean','Replay.lean'],{cwd:dir,env:stock})
   run('lean',['--root=.','-o','Arithmetic.olean','Arithmetic.lean'],{cwd:dir,env:{...stock,LEAN_PATH:dir}})
   const src='import Arithmetic\n'+[...new Set(batch.map(r=>srcs.get(r.name)))].map(m=>'import '+m).join('\n')+'\nnamespace Peanlib.FinLinear\nset_option maxHeartbeats 8000000\n'
   let good=batch.map((r,i)=>[r,i])
   while(good.length){
    const body=src+good.map(([r,i])=>proofText(r,i)).join('\n')+'\nend Peanlib.FinLinear\n'+good.map(([,i])=>'#print axioms '+exactName(i)).join('\n')+'\n'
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
   if(!good.length)continue
   const check='import FinExact\nopen Lean Elab Command\nrun_cmd liftTermElabM do\n  let pairs : Array (Name × Name × Name) := #['+good.map(([r,i])=>'(`'+r.name+',`'+exactName(i)+',`Peanlib.FinLinear.checked_'+i+')').join(',')+']\n  for (src, exact, checked) in pairs do\n    let env ← getEnv\n    let some info := env.find? src | throwError "source missing"\n    addDecl (.thmDecl {name := checked, levelParams := info.levelParams, type := info.type, value := .const exact []})\n'+good.map(([,i])=>'#print axioms Peanlib.FinLinear.checked_'+i).join('\n')+'\n'
   writeFileSync(join(dir,'CheckFinExact.lean'),check)
   const stdout=run('lean',['CheckFinExact.lean'],{cwd:dir,env})
   if(!good.every(([,i])=>stdout.includes("'Peanlib.FinLinear.checked_"+i+"' does not depend on any axioms")))throw Error(stdout)
   const rec=JSON.parse(read('.work/fin-linear-stage/evidence2/'+id+'/evidence.json'))
   for(const [r,i] of good)log.push({source:r.name,id,theorem:exactName(i),checked:'Peanlib.FinLinear.checked_'+i,task:r.task,arithmeticStatement:r.ast,bridgePath:id+'/FinExact.lean',freshPath:id+'/CheckFinExact.lean',evidence:rec.sha256})
   writeFileSync(join(base,'results2-'+idx+'.json'),JSON.stringify(log,null,2)+'\n')
   console.log('VERIFIED',id,good.map(([r])=>r.name).join(','), 'total',log.length)
 }catch(e){console.log('FAIL',id,e.message.slice(-900))}
}
await worker.close()


